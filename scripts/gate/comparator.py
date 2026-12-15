"""Trusted check of an untrusted Lean export.

The export (lean4export NDJSON) is produced from contributor code in a
credential-free job and is treated as adversarial data. This program runs
no contributor code. It

* parses the export strictly and rejects anything malformed or ambiguous;
* computes, for every exported declaration, the transitive set of axioms it
  depends on (types, values, proofs, constructors and recursor rules);
* fingerprints the closures of the protected statements and the standard
  axioms and compares them with scripts/gate/reference.json from main, so a
  redefined Nat, instance, iterate or axiom is detected;
* checks that verifiedCollatz has type ReferenceCollatz.Statement and that
  ReferenceCollatz.equivalent has type Collatz.Conjecture <-> Statement;
* replays the whole export in the nanoda kernel and the closure of the
  targets in con-ron (--verified), both independent of the Lean elaborator.

    python3 -I comparator.py EXPORT.ndjson --reference reference.json
        [--expect-modules FILE] [--nanoda BIN] [--conron BIN] [--no-kernel]
    python3 -I comparator.py EXPORT.ndjson --write-reference OUT.json

Fails closed: any parse error, missing record or checker failure gives
"ok": false and a nonzero exit.
"""
import argparse
import hashlib
import json
import os
import subprocess
import sys
import tempfile

STANDARD = {"propext": 1, "Classical.choice": 2, "Quot.sound": 4}
SORRY = 8
OTHER = 16
STATEMENT = "ReferenceCollatz.Statement"
EQUIVALENT = "ReferenceCollatz.equivalent"
CONJECTURE = "Collatz.Conjecture"
TARGET = "verifiedCollatz"
FINGERPRINTED = [STATEMENT, CONJECTURE, "propext", "Classical.choice", "Quot.sound", "sorryAx", "Iff"]
DECL_KINDS = ("axiom", "def", "thm", "opaque", "quot", "inductive")
MAX_LINE = 64 << 20


class ExportError(Exception):
    pass


class Export:
    def __init__(self):
        self.names = {0: ""}
        self.levels = {0: ("zero",)}
        self.exprs = []          # id -> tuple
        self.emask = []          # id -> axiom mask from already-declared constants
        self.efwd = {}           # id -> frozenset of names referenced before declaration
        self.decls = {}          # name -> dict(kind, block, mask, type, value, refs...)
        self.order = []
        self.lines = 0

    # ---- parsing -------------------------------------------------------
    def name(self, i):
        if i not in self.names:
            raise ExportError(f"undefined name id {i}")
        return self.names[i]

    def expr_ref(self, i):
        if not isinstance(i, int) or i < 0 or i >= len(self.exprs):
            raise ExportError(f"undefined expression id {i}")
        return i

    def level_ref(self, i):
        if i not in self.levels:
            raise ExportError(f"undefined level id {i}")
        return i

    def add_name(self, rec):
        i = rec["in"]
        if i in self.names or i != len(self.names):
            raise ExportError(f"name id {i} out of order")
        if "str" in rec:
            pre, s = rec["str"]["pre"], rec["str"]["str"]
            if not isinstance(s, str):
                raise ExportError("bad name component")
            p = self.name(pre)
            self.names[i] = f"{p}.{s}" if p else s
        elif "num" in rec:
            pre, n = rec["num"]["pre"], rec["num"]["i"]
            if not isinstance(n, int) or n < 0:
                raise ExportError("bad numeric name component")
            p = self.name(pre)
            self.names[i] = f"{p}.{n}" if p else str(n)
        else:
            raise ExportError("unknown name record")
        if self.names[i] in self._seen_names:
            # Two ids for one rendered name would make string comparisons ambiguous.
            raise ExportError(f"ambiguous name {self.names[i]!r}")
        self._seen_names.add(self.names[i])

    def add_level(self, rec):
        i = rec["il"]
        if i in self.levels or i != len(self.levels):
            raise ExportError(f"level id {i} out of order")
        if "succ" in rec:
            self.levels[i] = ("succ", self.level_ref(rec["succ"]))
        elif "max" in rec:
            a, b = rec["max"]
            self.levels[i] = ("max", self.level_ref(a), self.level_ref(b))
        elif "imax" in rec:
            a, b = rec["imax"]
            self.levels[i] = ("imax", self.level_ref(a), self.level_ref(b))
        elif "param" in rec:
            self.levels[i] = ("param", self.name(rec["param"]))
        else:
            raise ExportError("unknown level record")

    def add_expr(self, rec):
        i = rec["ie"]
        if i != len(self.exprs):
            raise ExportError(f"expression id {i} out of order")
        kids = ()
        consts = ()
        if "bvar" in rec:
            e = ("bvar", int(rec["bvar"]))
        elif "sort" in rec:
            e = ("sort", self.level_ref(rec["sort"]))
        elif "const" in rec:
            c = rec["const"]
            n = self.name(c["name"])
            e = ("const", n, tuple(self.level_ref(u) for u in c["us"]))
            consts = (n,)
        elif "app" in rec:
            a = rec["app"]
            e = ("app", self.expr_ref(a["fn"]), self.expr_ref(a["arg"]))
            kids = e[1:]
        elif "lam" in rec or "forallE" in rec:
            k = "lam" if "lam" in rec else "forallE"
            b = rec[k]
            self.name(b["name"])
            e = (k, self.expr_ref(b["type"]), self.expr_ref(b["body"]))
            kids = e[1:]
        elif "letE" in rec:
            b = rec["letE"]
            self.name(b["name"])
            e = ("letE", self.expr_ref(b["type"]), self.expr_ref(b["value"]), self.expr_ref(b["body"]))
            kids = e[1:]
        elif "proj" in rec:
            p = rec["proj"]
            n = self.name(p["typeName"])
            e = ("proj", n, int(p["idx"]), self.expr_ref(p["struct"]))
            kids = (e[3],)
            consts = (n,)
        elif "natVal" in rec:
            v = rec["natVal"]
            if not (isinstance(v, str) and v.isdigit()):
                raise ExportError("bad natVal")
            e = ("natVal", v)
        elif "strVal" in rec:
            if not isinstance(rec["strVal"], str):
                raise ExportError("bad strVal")
            e = ("strVal", rec["strVal"])
        elif "mdata" in rec:
            m = rec["mdata"]
            e = ("mdata", self.expr_ref(m["expr"]))
            kids = e[1:]
        else:
            raise ExportError(f"unknown expression record {sorted(rec)}")
        mask = 0
        fwd = set()
        for k in kids:
            mask |= self.emask[k]
            fwd |= self.efwd.get(k, frozenset())
        for n in consts:
            d = self.decls.get(n)
            if d is None:
                fwd.add(n)
            else:
                mask |= d["mask"]
        self.exprs.append(e)
        self.emask.append(mask)
        if fwd:
            self.efwd[i] = frozenset(fwd)

    def _parts(self, kind, body):
        """(name, type, [value exprs], entry) for each constant a record declares."""
        out = []
        if kind == "inductive":
            for t in body["types"]:
                out.append((t["name"], t["type"], [], "inductive", t))
            for c in body["ctors"]:
                out.append((c["name"], c["type"], [], "ctor", c))
            for r in body["recs"]:
                out.append((r["name"], r["type"], [rule["rhs"] for rule in r["rules"]], "rec", r))
        else:
            vals = [body["value"]] if "value" in body else []
            out.append((body["name"], body["type"], vals, kind, body))
        return out

    def add_decl(self, kind, body):
        parts = self._parts(kind, body)
        names = [self.name(p[0]) for p in parts]
        block = set(names)
        for entry in parts:
            e = entry[4]
            if e.get("isUnsafe") or e.get("safety", "safe") != "safe":
                raise ExportError(f"unsafe or partial declaration {self.name(entry[0])}")
        mask = 0
        fwd = set()
        for nm, ty, vals, sub, _ in parts:
            for x in [ty, *vals]:
                self.expr_ref(x)
                mask |= self.emask[x]
                fwd |= self.efwd.get(x, frozenset())
        own = 0
        if kind == "axiom":
            n = names[0]
            own = STANDARD.get(n, SORRY if n == "sorryAx" else OTHER)
        mask |= own
        # Mutual definitions may refer to each other; nothing else may be used before it is declared.
        mutual = set()
        if kind in ("def", "thm", "opaque"):
            mutual = {self.name(a) for a in body.get("all", [])}
        # The export is not strictly topological: references to constants declared
        # later are resolved after parsing.
        later = frozenset(fwd - block)
        for nm, ty, vals, sub, e in parts:
            n = self.name(nm)
            if n in self.decls:
                raise ExportError(f"duplicate declaration {n}")
            lps = tuple(self.name(p) for p in e.get("levelParams", []))
            self.decls[n] = {"kind": sub, "mask": mask, "type": ty, "values": vals, "block": names[0],
                             "lps": lps, "all": sorted(block | mutual), "later": later,
                             "extra": _shape(sub, e, self)}
            self.order.append(n)

    def parse(self, path):
        self._seen_names = {""}
        meta = False
        with open(path, "rb") as f:
            for raw in f:
                self.lines += 1
                if len(raw) > MAX_LINE:
                    raise ExportError("line too long")
                try:
                    rec = json.loads(raw)
                except ValueError:
                    raise ExportError(f"line {self.lines}: not JSON")
                if not isinstance(rec, dict):
                    raise ExportError(f"line {self.lines}: not an object")
                try:
                    if "meta" in rec:
                        if self.lines != 1:
                            raise ExportError("meta record not first")
                        meta = True
                        self.meta = rec["meta"]
                    elif "in" in rec:
                        self.add_name(rec)
                    elif "il" in rec:
                        self.add_level(rec)
                    elif "ie" in rec:
                        self.add_expr(rec)
                    else:
                        kinds = [k for k in DECL_KINDS if k in rec]
                        if len(kinds) != 1 or len(rec) != 1:
                            raise ExportError(f"unknown record {sorted(rec)[:4]}")
                        self.add_decl(kinds[0], rec[kinds[0]])
                except (KeyError, TypeError, ValueError) as ex:
                    raise ExportError(f"line {self.lines}: malformed record ({type(ex).__name__}: {ex})")
        if not meta:
            raise ExportError("missing meta record")
        # Forward references within mutual blocks: close masks over the block.
        changed = True
        while changed:
            changed = False
            for n in self.order:
                d = self.decls[n]
                m = d["mask"]
                for x in (*d["all"], *d["later"]):
                    if x not in self.decls:
                        raise ExportError(f"{n} uses undeclared {x}")
                    m |= self.decls[x]["mask"]
                if m != d["mask"]:
                    d["mask"] = m
                    changed = True
        return self

    # ---- structure -----------------------------------------------------
    def refs(self, n, with_proofs):
        """Constants mentioned by declaration n (theorem proofs only if with_proofs)."""
        d = self.decls[n]
        roots = [d["type"]]
        if with_proofs or d["kind"] != "thm":
            roots += d["values"]
        out, seen, stack = set(), set(), list(roots)
        while stack:
            i = stack.pop()
            if i in seen:
                continue
            seen.add(i)
            e = self.exprs[i]
            k = e[0]
            if k == "const":
                out.add(e[1])
            elif k == "proj":
                out.add(e[1])
                stack.append(e[3])
            elif k in ("app", "lam", "forallE", "letE", "mdata"):
                stack.extend(e[1:])
        return out | set(d["all"]) - {n}

    def closure(self, root):
        if root not in self.decls:
            raise ExportError(f"missing declaration {root}")
        seen, stack = set(), [root]
        while stack:
            n = stack.pop()
            if n in seen:
                continue
            if n not in self.decls:
                raise ExportError(f"{root}: closure misses {n}")
            seen.add(n)
            stack.extend(self.refs(n, with_proofs=False))
        return seen

    def _lhash(self, i, memo):
        if i in memo:
            return memo[i]
        l = self.levels[i]
        if l[0] == "zero":
            s = "z"
        elif l[0] == "param":
            s = "p" + l[1]
        else:
            s = l[0] + "(" + ",".join(self._lhash(j, memo) for j in l[1:]) + ")"
        memo[i] = s
        return s

    def ehash(self, root, memo, lmemo):
        # Iterative post-order; binder names and binder info are not part of the meaning.
        stack = [root]
        while stack:
            i = stack[-1]
            if i in memo:
                stack.pop()
                continue
            e = self.exprs[i]
            k = e[0]
            kids = e[1:] if k in ("app", "lam", "forallE", "letE", "mdata") else (e[3],) if k == "proj" else ()
            todo = [c for c in kids if c not in memo]
            if todo:
                stack.extend(todo)
                continue
            stack.pop()
            if k == "const":
                s = f"c {e[1]} " + ",".join(self._lhash(u, lmemo) for u in e[2])
            elif k == "sort":
                s = "s " + self._lhash(e[1], lmemo)
            elif k == "proj":
                s = f"j {e[1]} {e[2]} {memo[e[3]]}"
            elif k in ("bvar", "natVal", "strVal"):
                s = f"{k} {json.dumps(e[1])}"
            else:
                s = k + " " + " ".join(memo[c] for c in kids)
            memo[i] = hashlib.sha256(s.encode()).hexdigest()[:32]
        return memo[root]

    def dhash(self, n, memo, lmemo):
        d = self.decls[n]
        parts = [d["kind"], n, ",".join(d["lps"]), json.dumps(d["extra"], sort_keys=True),
                 self.ehash(d["type"], memo, lmemo)]
        if d["kind"] != "thm":
            parts += [self.ehash(v, memo, lmemo) for v in d["values"]]
        return hashlib.sha256("\n".join(parts).encode()).hexdigest()

    def fingerprint(self, root):
        memo, lmemo = {}, {}
        items = sorted((n, self.dhash(n, memo, lmemo)) for n in self.closure(root))
        h = hashlib.sha256("\n".join(f"{a} {b}" for a, b in items).encode()).hexdigest()
        return h, dict(items)

    def is_const(self, i, name):
        e = self.exprs[i]
        return e[0] == "const" and e[1] == name and e[2] == ()


def _shape(sub, e, ex):
    """Kernel-relevant metadata that the fingerprint must cover."""
    if sub == "inductive":
        return {k: e.get(k) for k in ("numParams", "numIndices", "isRec", "isReflexive", "numNested")} | {
            "ctors": [ex.name(c) for c in e.get("ctors", [])]}
    if sub == "ctor":
        return {k: e.get(k) for k in ("cidx", "numParams", "numFields")} | {"induct": ex.name(e["induct"])}
    if sub == "rec":
        return {k: e.get(k) for k in ("numParams", "numIndices", "numMotives", "numMinors", "k")} | {
            "rules": [[ex.name(r["ctor"]), r["nfields"]] for r in e.get("rules", [])]}
    if sub == "quot":
        return {"kind": e.get("kind")}
    if sub == "def":
        return {"hints": e.get("hints") if isinstance(e.get("hints"), str) else "regular"}
    return {}


def classify(mask):
    if mask & OTHER:
        return "nonstandard"
    if mask & SORRY:
        return "sorry"
    return "standard"


def subset_export(path, ex, roots, out):
    """Write the records needed for the closures of roots (with proofs) to out."""
    need, stack = set(), list(roots)
    while stack:
        n = stack.pop()
        if n in need:
            continue
        need.add(n)
        stack.extend(ex.refs(n, with_proofs=True))
    blocks = {ex.decls[n]["block"] for n in need}
    with open(path, "rb") as f, open(out, "wb") as g:
        for raw in f:
            rec = json.loads(raw)
            kinds = [k for k in DECL_KINDS if k in rec]
            if kinds:
                body = rec[kinds[0]]
                first = body["types"][0]["name"] if kinds[0] == "inductive" else body["name"]
                if ex.name(first) not in blocks:
                    continue
            g.write(raw)


def run_checker(cmd, timeout):
    try:
        r = subprocess.run(cmd, capture_output=True, timeout=timeout, env={"PATH": "/usr/bin:/bin"})
    except (OSError, subprocess.TimeoutExpired) as e:
        return False, f"{cmd[0]}: {type(e).__name__}"
    tail = (r.stdout + r.stderr).decode(errors="replace")[-600:]
    return r.returncode == 0, tail


def replay_export(path, nanoda):
    with tempfile.TemporaryDirectory() as tmp:
        cfg = os.path.join(tmp, "nanoda.json")
        with open(cfg, "w") as f:
            json.dump({"export_file_path": os.path.abspath(path), "use_stdin": False,
                       "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"],
                       "unpermitted_axiom_hard_error": False,
                       "nat_extension": True, "string_extension": True,
                       "print_success_message": True}, f)
        ok, tail = run_checker([nanoda, cfg], 3600)
        return {"ok": ok, "log": tail}


def kernel(path, ex, nanoda, conron, roots):
    results = {"nanoda": replay_export(path, nanoda)}
    with tempfile.TemporaryDirectory() as tmp:
        sub = os.path.join(tmp, "targets.ndjson")
        subset_export(path, ex, roots, sub)
        ok, tail = run_checker([conron, "--verified", "--jobs=4", sub], 3600)
        results["con-ron"] = {"ok": ok, "log": tail}
    return results


def evaluate(path, reference=None, expect_modules=None, nanoda=None, conron=None, kernel_check=True):
    out = {"ok": False, "errors": [], "warnings": [], "statement": "broken", "proof": "unverified",
           "axioms": "nonstandard", "conjecture_changed": True, "declarations": 0}
    try:
        ex = Export().parse(path)
    except (ExportError, OSError, RecursionError) as e:
        out["errors"].append(f"export rejected: {e}")
        return out, None
    out["declarations"] = len(ex.decls)
    worst = 0
    bad = {"sorry": [], "nonstandard": []}
    for n in ex.order:
        m = ex.decls[n]["mask"]
        worst |= m
        c = classify(m)
        if c != "standard" and len(bad[c]) < 20:
            bad[c].append(n)
    out["axioms"] = classify(worst)
    out["sorry_examples"] = bad["sorry"]
    out["nonstandard_examples"] = bad["nonstandard"]
    if reference is None:
        return out, ex
    try:
        prints = {r: ex.fingerprint(r)[0] for r in FINGERPRINTED if r in ex.decls}
    except ExportError as e:
        out["errors"].append(str(e))
        return out, ex
    for r in ("propext", "Classical.choice", "Quot.sound", "sorryAx", "Iff", STATEMENT):
        if r in prints and prints[r] != reference["fingerprints"].get(r):
            out["errors"].append(f"{r}: definition differs from the reference")
    if STATEMENT not in ex.decls or EQUIVALENT not in ex.decls:
        out["errors"].append("the reference statement or the equivalence is missing")
    else:
        d = ex.decls[EQUIVALENT]
        t = ex.exprs[d["type"]]
        ok_type = (d["kind"] == "thm" and d["lps"] == () and t[0] == "app" and ex.exprs[t[1]][0] == "app"
                   and ex.is_const(ex.exprs[t[1]][1], "Iff") and ex.is_const(ex.exprs[t[1]][2], CONJECTURE)
                   and ex.is_const(t[2], STATEMENT))
        if not ok_type:
            out["errors"].append("ReferenceCollatz.equivalent does not have type Collatz.Conjecture <-> Statement")
        elif not any(e.endswith("differs from the reference") for e in out["errors"]) \
                and classify(d["mask"]) == "standard":
            out["statement"] = "matches"
    out["conjecture_changed"] = prints.get(CONJECTURE) != reference["fingerprints"].get(CONJECTURE)
    roots = [r for r in (EQUIVALENT, TARGET) if r in ex.decls]
    if TARGET in ex.decls:
        d = ex.decls[TARGET]
        if d["kind"] == "thm" and d["lps"] == () and ex.is_const(d["type"], STATEMENT) \
                and classify(d["mask"]) == "standard" and out["statement"] == "matches":
            out["proof"] = "verified"
        else:
            out["errors"].append("verifiedCollatz is present but is not a standard-axiom proof of Statement")
    if expect_modules is not None:
        names = set(ex.decls)
        missing = [n for n in expect_modules if n not in names]
        if missing:
            out["errors"].append(f"export misses {len(missing)} listed declarations, e.g. {missing[:5]}")
    if kernel_check:
        k = kernel(path, ex, nanoda, conron, roots)
        out["kernel"] = k
        for name, r in k.items():
            if not r["ok"]:
                out["errors"].append(f"{name} rejected the export")
    else:
        out["warnings"].append("kernel replay skipped")
    if out["errors"]:
        out["statement"] = "broken" if out["statement"] != "matches" or any(
            "rejected the export" in e or "differs" in e for e in out["errors"]) else out["statement"]
        if any("rejected the export" in e for e in out["errors"]):
            out["proof"] = "unverified"
    out["ok"] = not out["errors"] and kernel_check
    return out, ex


def main(argv=None):
    p = argparse.ArgumentParser()
    p.add_argument("export")
    p.add_argument("--reference")
    p.add_argument("--write-reference")
    p.add_argument("--expect-decls", help="file with one declaration name per line that must be exported")
    p.add_argument("--nanoda", default="nanoda_bin")
    p.add_argument("--conron", default="con-ron")
    p.add_argument("--no-kernel", action="store_true")
    a = p.parse_args(argv)
    if a.write_reference:
        ex = Export().parse(a.export)
        ref = {"comment": "Fingerprints of protected declarations; regenerate only by owner decision.",
               "fingerprints": {r: ex.fingerprint(r)[0] for r in FINGERPRINTED if r in ex.decls}}
        with open(a.write_reference, "w") as f:
            json.dump(ref, f, indent=1, sort_keys=True)
            f.write("\n")
        return 0
    ref = json.load(open(a.reference)) if a.reference else None
    exp = None
    if a.expect_decls:
        exp = [l.strip() for l in open(a.expect_decls) if l.strip()]
    out, _ = evaluate(a.export, ref, exp, a.nanoda, a.conron, not a.no_kernel)
    print(json.dumps(out, indent=1))
    return 0 if out["ok"] else 1


if __name__ == "__main__":
    sys.exit(main())
