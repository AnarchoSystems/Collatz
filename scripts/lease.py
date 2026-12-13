#!/usr/bin/env python3
"""Deterministic research leases (coordination/README.md).

A lease reserves a research *scope* (hierarchical keys such as
`steer/composite`) for one claimant until a UTC expiry. Each lease is one
JSON file in coordination/leases/, so concurrent grants rebase without
textual conflicts. Semantic conflicts are caught by `validate`, which every
writer runs after `git pull --rebase` and before `git push`. Pushes to main
are fast-forward only, so this serializes grants: a grant that collides
with one already on main is withdrawn by its author before pushing.

Authority relies on trusted writers to main, not the --by argument. External
grants are disabled pending an approved and tested activation.

Commands (run from the repository root):

    python3 scripts/lease.py list [--all] [--now T]
    python3 scripts/lease.py grant --task R3 --scope steer/composite \
        --claimant claude-opus --by claude-opus [--hours 24] [--now T]
    python3 scripts/lease.py renew    --id ID --by WHO [--hours H] [--now T]
    python3 scripts/lease.py release  --id ID --by WHO [--note TEXT] [--now T]
    python3 scripts/lease.py submit   --id ID --by WHO --ref PR-or-commit [--now T]
    python3 scripts/lease.py withdraw --id ID --by WHO [--note TEXT] [--now T]
    python3 scripts/lease.py expire [--now T]
    python3 scripts/lease.py validate [--base origin/main] [--now T]

Times are ISO 8601 UTC (2026-12-13T15:00:00Z); --now makes every command
deterministic. Exit status 0 on success, 1 on a refused or invalid action.
"""
import argparse
import datetime as dt
import json
import os
import re
import subprocess
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
EVENTS = ("grant", "renew", "release", "submit", "withdraw", "expire")
ENDING = ("release", "withdraw", "expire")
MAX_HOURS = 24 * 14


class Refused(Exception):
    pass


# ---------- time and files ----------

def parse_time(s):
    if not re.fullmatch(r"\d{4}-\d\d-\d\dT\d\d:\d\d:\d\dZ", s or ""):
        raise Refused(f"bad time {s!r}; use YYYY-MM-DDTHH:MM:SSZ")
    return dt.datetime.strptime(s, "%Y-%m-%dT%H:%M:%SZ").replace(tzinfo=dt.timezone.utc)


def fmt_time(t):
    return t.strftime("%Y-%m-%dT%H:%M:%SZ")


def now_of(args):
    if args.now:
        return parse_time(args.now)
    return dt.datetime.now(dt.timezone.utc).replace(microsecond=0)


def coord(root):
    return os.path.join(root, "coordination")


def load_json(path):
    with open(path, encoding="utf-8") as f:
        return json.load(f)


def save_lease(root, lease):
    d = os.path.join(coord(root), "leases")
    os.makedirs(d, exist_ok=True)
    with open(os.path.join(d, lease["id"] + ".json"), "w", encoding="utf-8") as f:
        json.dump(lease, f, indent=2, sort_keys=True, ensure_ascii=False)
        f.write("\n")


def load_leases(root):
    d = os.path.join(coord(root), "leases")
    if not os.path.isdir(d):
        return []
    out = []
    for name in sorted(os.listdir(d)):
        if name.endswith(".json"):
            lease = load_json(os.path.join(d, name))
            if lease.get("id") + ".json" != name:
                raise Refused(f"{name}: file name does not match id")
            out.append(lease)
    return out


def authority(root):
    m = load_json(os.path.join(coord(root), "maintainers.json"))
    return set(m.get("maintainers", [])), set(m.get("internal_agents", []))


def activation_open(root):
    path = os.path.join(coord(root), "ACTIVATION.md")
    if not os.path.exists(path):
        return False
    with open(path, encoding="utf-8") as f:
        for line in f:
            if line.strip().lower().startswith("status:"):
                return line.split(":", 1)[1].strip().lower() == "open"
    return False


def task_known(root, task):
    """R<n> must appear as a reserve entry in Collatz/BACKLOG.md; issue#<n>
    refers to a maintainer-created GitHub issue (checked by the granter)."""
    if re.fullmatch(r"issue#\d+", task):
        return True
    if not re.fullmatch(r"R\d+", task):
        return False
    with open(os.path.join(root, "Collatz", "BACKLOG.md"), encoding="utf-8") as f:
        return re.search(r"^\s*[*-] \*\*" + task + r"\b", f.read(), re.M) is not None


# ---------- lease semantics ----------

def norm_scope(s):
    s = s.strip().strip("/").lower()
    if not re.fullmatch(r"[a-z0-9][a-z0-9_.-]*(/[a-z0-9][a-z0-9_.-]*)*", s):
        raise Refused(f"bad scope {s!r}; use lowercase keys like steer/composite")
    return s


def scopes_overlap(a, b):
    pa, pb = a.split("/"), b.split("/")
    n = min(len(pa), len(pb))
    return pa[:n] == pb[:n]


def end_time(lease):
    """When the lease stopped holding its scope (None if it has not)."""
    for ev in lease["history"]:
        if ev["event"] in ENDING:
            return parse_time(ev["at"])
    return None


def holds_at(lease, t):
    if withdrawn(lease) or parse_time(lease["granted_at"]) > t:
        return False
    if parse_time(lease["expires_at"]) <= t:
        return False
    e = end_time(lease)
    return e is None or e > t


def interval(lease):
    start = parse_time(lease["granted_at"])
    stop = parse_time(lease["expires_at"])
    e = end_time(lease)
    if e is not None and e < stop:
        stop = e
    return start, stop


def withdrawn(lease):
    return any(ev["event"] == "withdraw" for ev in lease["history"])


def collisions(leases):
    """Pairs of leases whose scopes overlap while both hold them. A withdrawn
    lease is void: it lost a race before reaching main and never held."""
    out = []
    leases = [x for x in leases if not withdrawn(x)]
    for i, a in enumerate(leases):
        for b in leases[i + 1:]:
            if not any(scopes_overlap(x, y) for x in a["scope"] for y in b["scope"]):
                continue
            (s1, e1), (s2, e2) = interval(a), interval(b)
            if s1 < e2 and s2 < e1:
                out.append((a, b))
    return out


def winner(a, b):
    """Deterministic priority: earlier grant wins, then smaller id."""
    return a if (a["granted_at"], a["id"]) <= (b["granted_at"], b["id"]) else b


def find(leases, lid):
    for lease in leases:
        if lease["id"] == lid:
            return lease
    raise Refused(f"no lease {lid}")


def may_act(root, lease, who):
    maint, agents = authority(root)
    return who == lease["claimant"] or who in maint or who in agents


# ---------- commands ----------

def cmd_grant(root, args, t):
    maint, agents = authority(root)
    who, claimant = args.by, args.claimant
    if who not in maint and who not in agents:
        raise Refused(f"{who!r} is not in coordination/maintainers.json")
    external = claimant not in maint and claimant not in agents
    if external:
        raise Refused("external lease grants are not implemented or activated")
    if who in agents and not external and claimant != who:
        raise Refused("an internal agent grants internal leases only to itself")
    if not task_known(root, args.task):
        raise Refused(f"task {args.task!r} is not a reserve entry R<n> in BACKLOG.md "
                      "or issue#<n>")
    if not (0 < args.hours <= MAX_HOURS):
        raise Refused(f"hours must be in (0, {MAX_HOURS}]")
    if not re.fullmatch(r"[A-Za-z0-9][A-Za-z0-9_.-]{0,38}", claimant):
        raise Refused(f"bad claimant {claimant!r}")
    scope = sorted({norm_scope(s) for s in args.scope})
    leases = load_leases(root)
    for other in leases:
        if holds_at(other, t) and any(scopes_overlap(x, y) for x in scope for y in other["scope"]):
            raise Refused(f"scope collides with active lease {other['id']} "
                          f"({', '.join(other['scope'])}, until {other['expires_at']})")
    lid = f"{t:%Y%m%dT%H%M%SZ}-{claimant}-{args.task}".replace("#", "")
    if any(lease["id"] == lid for lease in leases):
        raise Refused(f"lease {lid} exists")
    lease = {
        "id": lid, "task": args.task, "scope": scope, "claimant": claimant,
        "kind": "external" if external else "internal", "granted_by": who,
        "granted_at": fmt_time(t),
        "expires_at": fmt_time(t + dt.timedelta(hours=args.hours)),
        "history": [{"at": fmt_time(t), "event": "grant", "by": who,
                     "until": fmt_time(t + dt.timedelta(hours=args.hours)),
                     "note": args.note or ""}],
    }
    save_lease(root, lease)
    print(f"granted {lid} until {lease['expires_at']}")


def append_event(root, args, t, event):
    leases = load_leases(root)
    lease = find(leases, args.id)
    if not may_act(root, lease, args.by):
        raise Refused(f"{args.by!r} may not act on {lease['id']}")
    if t < parse_time(lease["history"][-1]["at"]):
        raise Refused("time goes backwards")
    ended = end_time(lease)
    if event in ("renew", "release", "withdraw") and ended is not None:
        raise Refused(f"{lease['id']} already ended")
    if event == "renew":
        if not holds_at(lease, t):
            raise Refused(f"{lease['id']} is not active; grant a new lease")
        if not (0 < args.hours <= MAX_HOURS):
            raise Refused(f"hours must be in (0, {MAX_HOURS}]")
        new_expiry = fmt_time(t + dt.timedelta(hours=args.hours))
        if new_expiry <= lease["expires_at"]:
            raise Refused("renewal must extend the current expiry")
        lease["expires_at"] = new_expiry
        if any(lease in pair for pair in collisions(leases)):
            raise Refused("renewal would overlap another lease")
    ev = {"at": fmt_time(t), "event": event, "by": args.by, "note": getattr(args, "note", "") or ""}
    if event == "renew":
        ev["until"] = lease["expires_at"]
    if event == "submit":
        ev["ref"] = args.ref
        ev["late"] = parse_time(lease["expires_at"]) <= t or ended is not None
    lease["history"].append(ev)
    save_lease(root, lease)
    print(f"{event} {lease['id']}" + (f" until {lease['expires_at']}" if event == "renew" else ""))


def cmd_expire(root, args, t):
    n = 0
    for lease in load_leases(root):
        if end_time(lease) is None and parse_time(lease["expires_at"]) <= t:
            at = max(lease["expires_at"], lease["history"][-1]["at"])
            lease["history"].append({"at": at, "event": "expire",
                                     "by": "lease.py", "note": ""})
            save_lease(root, lease)
            n += 1
    print(f"expired {n} lease(s)")


def status(lease, t):
    e = [ev["event"] for ev in lease["history"]]
    if "submit" in e and end_time(lease) is None and parse_time(lease["expires_at"]) > t:
        return "active (submitted)"
    for x, word in (("release", "released"), ("withdraw", "withdrawn"), ("expire", "expired")):
        if x in e:
            return word + (" (submitted)" if "submit" in e else "")
    return "active" if parse_time(lease["expires_at"]) > t else "expired (unrecorded)"


def cmd_list(root, args, t):
    rows = load_leases(root)
    shown = 0
    for lease in rows:
        st = status(lease, t)
        if not args.all and not holds_at(lease, t):
            continue
        shown += 1
        print(f"{lease['id']}  {lease['task']}  {','.join(lease['scope'])}  "
              f"{lease['claimant']} ({lease['kind']})  until {lease['expires_at']}  {st}")
    if shown == 0:
        print("no active leases" if not args.all else "no leases")


def validate(root, t, base=None):
    errors = []
    maint, agents = authority(root)
    leases = load_leases(root)
    for lease in leases:
        before = len(errors)
        lid = lease.get("id", "?")
        for k in ("id", "task", "scope", "claimant", "kind", "granted_by",
                  "granted_at", "expires_at", "history"):
            if k not in lease:
                errors.append(f"{lid}: missing {k}")
        if len(errors) != before:
            continue
        try:
            g, x = parse_time(lease["granted_at"]), parse_time(lease["expires_at"])
            times = [parse_time(ev["at"]) for ev in lease["history"]]
        except Refused as e:
            errors.append(f"{lid}: {e}")
            continue
        if x <= g:
            errors.append(f"{lid}: expires before it is granted")
        if lease["granted_by"] not in maint | agents:
            errors.append(f"{lid}: granted by {lease['granted_by']!r}, not a maintainer or agent")
        external = lease["claimant"] not in maint | agents
        if lease["kind"] not in ("internal", "external") or (lease["kind"] == "external") != external:
            errors.append(f"{lid}: kind does not match claimant")
        if external:
            errors.append(f"{lid}: external grants are not enabled")
        if lease["granted_by"] in agents and lease["claimant"] != lease["granted_by"]:
            errors.append(f"{lid}: agent may only grant itself an internal lease")
        if not re.fullmatch(r"(?:R\d+|issue#\d+)", lease["task"]) or not lease["scope"]:
            errors.append(f"{lid}: invalid task or empty scope")
        if not lease["history"]:
            errors.append(f"{lid}: empty history")
            continue
        if lease["history"][0]["event"] != "grant" or times[0] != g:
            errors.append(f"{lid}: history must start with the grant")
        if lease["history"][0].get("by") != lease["granted_by"]:
            errors.append(f"{lid}: grant history does not match granter")
        if times != sorted(times):
            errors.append(f"{lid}: history out of order")
        if any(ev["event"] not in EVENTS for ev in lease["history"]):
            errors.append(f"{lid}: unknown event")
        if sum(ev["event"] in ENDING for ev in lease["history"]) > 1:
            errors.append(f"{lid}: ended twice")
        expiry = None
        ended = False
        for i, ev in enumerate(lease["history"]):
            event = ev["event"]
            if event == "grant" and i != 0:
                errors.append(f"{lid}: repeated grant")
            allowed = maint | agents | {lease["claimant"]}
            if event == "expire":
                allowed = {"lease.py"}
            if i and ev.get("by") not in allowed:
                errors.append(f"{lid}: unauthorized event actor")
            if event in ("grant", "renew"):
                try:
                    until = parse_time(ev.get("until"))
                    if until <= times[i] or (expiry is not None and
                                             (times[i] >= expiry or until <= expiry)):
                        errors.append(f"{lid}: invalid {event} expiry")
                    if ended:
                        errors.append(f"{lid}: {event} after ending")
                    expiry = until
                except Refused as e:
                    errors.append(f"{lid}: {e}")
            if event in ENDING:
                ended = True
        if expiry != x:
            errors.append(f"{lid}: expiry does not match history")
        try:
            for s in lease["scope"]:
                if norm_scope(s) != s:
                    errors.append(f"{lid}: scope {s!r} not normalized")
        except Refused as e:
            errors.append(f"{lid}: {e}")
    old = []
    if base is not None:
        try:
            paths = subprocess.run(["git", "-C", root, "ls-tree", "-r", "--name-only", base,
                                    "coordination/leases/"], capture_output=True, text=True,
                                   check=True).stdout.splitlines()
            old = [path for path in paths if path.endswith(".json")]
        except subprocess.CalledProcessError as e:
            errors.append(f"cannot read {base}: {e.stderr.strip()}")
        current = {lease["id"]: lease for lease in leases}
        for path in old:
            blob = subprocess.run(["git", "-C", root, "show", f"{base}:{path}"],
                                  capture_output=True, text=True, check=True).stdout
            prev = json.loads(blob)
            cur = current.get(prev["id"])
            if cur is None:
                errors.append(f"{prev['id']}: deleted relative to {base} (ledger is append-only)")
                continue
            fixed = ("task", "scope", "claimant", "kind", "granted_by", "granted_at")
            if any(prev[k] != cur[k] for k in fixed):
                errors.append(f"{prev['id']}: grant fields changed relative to {base}")
            if cur["history"][:len(prev["history"])] != prev["history"]:
                errors.append(f"{prev['id']}: history rewritten relative to {base}")
            if any(ev["event"] == "withdraw"
                   for ev in cur["history"][len(prev["history"]):]):
                errors.append(f"{prev['id']}: cannot withdraw a lease already on {base}")
    if not errors:
        base_ids = {os.path.basename(path)[:-5] for path in old}
        for a, b in collisions(leases):
            if (a["id"] in base_ids) != (b["id"] in base_ids):
                w = a if a["id"] in base_ids else b
            else:
                w = winner(a, b)
            lose = b if w is a else a
            errors.append(f"collision: {a['id']} and {b['id']} overlap; "
                          f"{lose['id']} must be withdrawn")
    return errors


def cmd_validate(root, args, t):
    errors = validate(root, t, args.base)
    for e in errors:
        print("INVALID:", e)
    if errors:
        raise Refused(f"{len(errors)} problem(s)")
    print("ledger valid")


def main(argv=None, root=ROOT):
    p = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    sub = p.add_subparsers(dest="cmd", required=True)
    for name in ("list", "grant", "renew", "release", "submit", "withdraw", "expire", "validate"):
        q = sub.add_parser(name)
        q.add_argument("--now")
        if name == "list":
            q.add_argument("--all", action="store_true")
        if name == "grant":
            q.add_argument("--task", required=True)
            q.add_argument("--scope", required=True, action="append")
            q.add_argument("--claimant", required=True)
            q.add_argument("--hours", type=float, default=24)
        if name in ("renew", "release", "submit", "withdraw"):
            q.add_argument("--id", required=True)
        if name in ("grant", "renew", "release", "submit", "withdraw"):
            q.add_argument("--by", required=True)
            q.add_argument("--note", default="")
        if name == "renew":
            q.add_argument("--hours", type=float, default=24)
        if name == "submit":
            q.add_argument("--ref", required=True)
        if name == "validate":
            q.add_argument("--base")
    args = p.parse_args(argv)
    try:
        t = now_of(args)
        if args.cmd == "grant":
            cmd_grant(root, args, t)
        elif args.cmd in ("renew", "release", "submit", "withdraw"):
            append_event(root, args, t, args.cmd)
        elif args.cmd == "expire":
            cmd_expire(root, args, t)
        elif args.cmd == "list":
            cmd_list(root, args, t)
        else:
            cmd_validate(root, args, t)
    except Refused as e:
        print("refused:", e, file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
