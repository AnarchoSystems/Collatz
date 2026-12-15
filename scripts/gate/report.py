"""verify.yml report job: publish the outcome of trusted jobs. Runs no Lean.

Legacy manual PR diagnostics can post a diagnostic `gate` status.
This status never authorizes V2 publication. Main mode publishes
the computed badges. Inputs come only from trusted job outputs (env):
PR, HEAD_SHA, BASE_SHA, POLICY, RESULT, BUILD, CHECK, RUN_URL.
"""
import json
import os
import re
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import ghapi  # noqa: E402

HEX = re.compile(r"[0-9a-f]{40}")
CONTEXT = "gate"


def decide(policy, result, build, check):
    """Pure decision: (state, description, labels, notes, owner)."""
    if not isinstance(policy, dict) or policy.get("verdict") not in ("pass", "behind", "reject", "escalate"):
        return "error", "policy check did not complete", [], ["The policy check did not complete."], False
    v = policy["verdict"]
    if v == "behind":
        return "failure", "behind main: update the branch", [], [], False
    if v == "escalate":
        labels = ["needs-owner"]
        if any("outside the automatic-merge boundary" in x for x in policy.get("escalate", [])):
            labels.append("process-change")
        return "failure", "needs the owner: outside the automatic boundary", labels, \
            policy.get("escalate", []) + policy.get("reject", []), True
    if v == "reject":
        return "failure", "policy: see the comment", [], policy.get("reject", []), False
    patch = policy.get("patch_id") or ""
    if build != "success" or check != "success" or not isinstance(result, dict) or not isinstance(result.get("summary"), dict):
        why = "the build did not complete" if build != "success" else "the trusted check did not complete"
        return "failure", why, [], [f"Verification incomplete: {why} (build {build}, check {check})."], False
    s = result["summary"]
    errors = [str(e) for e in result.get("errors", [])]
    if s.get("build") != "ok":
        return "failure", "does not build", [], errors or ["The candidate does not build."], False
    if s.get("conjecture_changed"):
        return "failure", "needs the owner: Collatz.Conjecture changed", ["needs-owner"], \
            ["The definition of `Collatz.Conjecture` (or something it depends on) changed. "
             "The equivalence proof still checks, but the owner decides such changes."], True
    if not errors and s.get("conjecture_changed") is False and s.get("ok") is True and s.get("axioms") == "standard" and s.get("statement") == "matches" \
            and s.get("kernel") == "ok":
        if not HEX.fullmatch(patch):
            return "error", "missing patch id", [], [], False
        return "success", f"ok patch={patch}", [], [], False
    notes = errors[:]
    if s.get("axioms") != "standard":
        notes.append(f"Axiom audit: {s.get('axioms')} (only propext, Classical.choice and Quot.sound are allowed).")
    if s.get("statement") != "matches":
        notes.append("The reference statement check failed.")
    if s.get("kernel") != "ok":
        notes.append("The independent kernel replay rejected the export.")
    return "failure", "verification failed: see the comment", [], notes, False


def post_pr(gh, pr, head, base, state, desc, labels, notes, owner, run_url):
    gh.request("POST", gh.r(f"statuses/{head}"), {
        "state": state, "context": CONTEXT, "target_url": run_url,
        "description": (desc if state != "success" else f"{desc} base={base}")[:140]})
    if labels:
        gh.request("POST", gh.r(f"issues/{pr}/labels"), {"labels": labels})
    if not notes and not owner:
        return
    marker = f"<!-- verify-note head={head} -->"
    for c in gh.paged(gh.r(f"issues/{pr}/comments"), limit=300):
        if c["user"]["login"] == ghapi.BOT and marker in (c.get("body") or ""):
            return
    lines = [f"Verification of `{head[:12]}` against main `{base[:12]}`: **{ghapi.sanitize(desc, 140)}**.", ""]
    if owner:
        lines += [f"@{ghapi.OWNER}: this pull request needs your decision; automatic merging is off for it.", ""]
    if notes:
        lines += ["Findings (contributor-derived text is quoted as data):", ghapi.quote("\n".join(notes[:30])), ""]
    lines += [f"[Run]({run_url})", marker]
    gh.request("POST", gh.r(f"issues/{pr}/comments"), {"body": "\n".join(lines)})


def publish_main(gh, head, result):
    import badge
    s = (result or {}).get("summary") or {}
    complete = s.get("build") == "ok" and s.get("kernel") == "ok"
    if not complete:
        s = {}
    # Store immutable per-run evidence independently of mutable front-page badges.
    if os.environ.get("GITHUB_RUN_ID"):
        import base64
        run = os.environ["GITHUB_RUN_ID"]
        attempt = os.environ["GITHUB_RUN_ATTEMPT"]
        payload = dict(sha=head,run=run,attempt=attempt,mechanical=certifiable(result),
                       scope="Exported Lean declarations, reference closure, historical Lean preservation and independent kernel replay",
                       summary=s)
        name = f"reports/{head}/{run}-{attempt}.json"
        gh.request("PUT",gh.r("contents/"+name),dict(message="Mechanical report "+head,
                   branch="badges",content=base64.b64encode((json.dumps(payload,indent=2)+"\n").encode()).decode()))
    if gh.get(gh.r("branches/main"))["commit"]["sha"] != head:
        print("superseded by a newer main; retaining exact report only")
        return 0 if certifiable(result) else 1
    statement = ("yes", "green") if s.get("statement") == "matches" and s.get("conjecture_changed") is False else ("no", "red")
    proof = ("yes", "green") if s.get("proof") == "verified" and s.get("ok") is True and s.get("conjecture_changed") is False else ("sorry", "red")
    axioms = {"standard": ("yes", "green"), "sorry": ("sorry", "orange")}.get(s.get("axioms"), ("no", "red"))
    if not complete:
        statement = proof = axioms = ("unknown", "red")
    build = ("ok", "green") if certifiable(result) else (("failed", "red") if complete else ("unknown", "red"))
    entries = []
    for fname, label, (msg, color) in (("build.svg", "kernel verification", build),
                                       ("statement.svg", "statement matches Mathlib", statement),
                                       ("collatz.svg", "Collatz proven", proof),
                                       ("axioms.svg", "standard axioms used", axioms),
                                       ("revision.svg", "verification badges checked at", (head[:10], "grey"))):
        entries.append(dict(path=fname, mode="100644", type="blob",
                            content=badge.render(label, msg, color, head)))
    # Publish the entire badge snapshot together, preserving immutable reports.
    for attempt in range(3):
        parent = gh.get(gh.r("git/ref/heads/badges"))["object"]["sha"]
        base_tree = gh.get(gh.r("git/commits/"+parent))["tree"]["sha"]
        tree = gh.request("POST", gh.r("git/trees"), dict(base_tree=base_tree, tree=entries))["sha"]
        if tree == base_tree:
            break
        commit = gh.request("POST", gh.r("git/commits"),
                            dict(message="Computed badges for "+head, tree=tree, parents=[parent]))["sha"]
        if gh.get(gh.r("branches/main"))["commit"]["sha"] != head:
            print("superseded by a newer main; retaining exact report only")
            return 0 if certifiable(result) else 1
        try:
            gh.request("PATCH", gh.r("git/refs/heads/badges"), dict(sha=commit, force=False))
            break
        except ghapi.APIError as e:
            if e.status not in (409, 422) or attempt == 2:
                raise
    print(f"badges: statement={statement[0]} proof={proof[0]} axioms={axioms[0]}")
    # A build with holes is useful evidence but cannot advance verified.
    return 0 if certifiable(result) else 1


def certifiable(result):
    s = (result or {}).get("summary") or {}
    return (type(s.get("preserved")) is int and s["preserved"]>=0 and s.get("ok") is True and s.get("conjecture_changed") is False
            and s.get("build") == "ok" and s.get("kernel") == "ok"
            and s.get("statement") == "matches" and s.get("axioms") == "standard"
            and s.get("proof") in ("verified", "unverified") and not result.get("errors"))


def load(name):
    try:
        return json.loads(os.environ.get(name) or "null")
    except ValueError:
        return None


def main():
    sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), ".."))
    pr, head, base = os.environ.get("PR", ""), os.environ["HEAD_SHA"], os.environ["BASE_SHA"]
    if not HEX.fullmatch(head) or not HEX.fullmatch(base) or not (pr == "" or pr.isdigit()):
        raise SystemExit("malformed inputs")
    gh = ghapi.GitHub()
    result = load("RESULT")
    if pr == "":
        if any(os.environ.get(k) != "success" for k in ("CHECK","BUILD","INVENTORY")):
            result = None
        return publish_main(gh, head, result)
    policy = load("POLICY")
    if policy and policy.get("verdict") == "pass" and os.environ.get("INVENTORY") != "success":
        if os.environ.get("INVENTORY") != "failure" or os.environ.get("REJECTED") != "true":
            post_pr(gh, int(pr), head, base, "error", "the inventory did not complete",
                    [], [], False, os.environ["RUN_URL"])
            return 0
        policy = {"verdict": "reject", "reject": [
            "Independent source replay failed. Check the inventory job for unsupported syntax, "
            "audit edits, imports or kernel errors. Revise the contribution or request owner review."]}
    state, desc, labels, notes, owner = decide(policy, result, os.environ.get("BUILD"), os.environ.get("CHECK"))
    print(json.dumps({"state": state, "description": desc, "labels": labels}))
    post_pr(gh, int(pr), head, base, state, desc, labels, notes, owner, os.environ["RUN_URL"])
    return 0


if __name__ == "__main__":
    sys.exit(main())
