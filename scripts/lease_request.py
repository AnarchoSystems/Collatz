"""Trusted upstream workflow entry point; local invocation is not authorization."""
import os
import re
from pathlib import Path
import lease

def main():
    if os.environ.get("GITHUB_REPOSITORY") != "AnarchoSystems/Collatz" or os.environ.get("GITHUB_ACTOR") != "AnarchoSystems":
        raise SystemExit("Upstream maintainer dispatch required")
    agent = os.environ["REQUEST_AGENT"]
    if agent not in {"astra", "claude-opus"}:
        raise SystemExit("Unknown agent")
    action = os.environ["REQUEST_ACTION"]
    if action == "grant":
        task = os.environ["REQUEST_TASK"]
        body = (Path(lease.ROOT) / "Collatz/BACKLOG.md").read_text()
        ready = body.split("## Ready reserve\n", 1)[1].split("\n## ", 1)[0]
        matches = re.findall(r"^\* \*\*(R\d+)\*\* \(`([a-z0-9_./-]+)`\):", ready, re.M)
        scopes = [scope for key, scope in matches if key == task]
        if len(scopes) != 1:
            raise SystemExit("Task not uniquely approved in ready reserve")
        # The maintainer holds every internal lease and delegates the work to
        # the harness; the agent label only records who requested it.
        args = ["grant", "--task", task, "--scope", scopes[0], "--claimant", "AnarchoSystems",
                "--by", "AnarchoSystems", "--note", f"delegated to {agent}"]
    elif action in {"renew", "release", "submit"}:
        lid = os.environ["REQUEST_ID"]
        row = lease.find(lease.load_leases(lease.ROOT), lid)
        # Internal leases belong to the maintainer, whatever agent label
        # they were granted under; either internal agent may continue them.
        if row["kind"] != "internal":
            raise SystemExit("Not an internal lease")
        args = [action, "--id", lid, "--by", "AnarchoSystems", "--note", f"by {agent}"]
        if action == "submit":
            ref = os.environ["REQUEST_SUBMISSION"]
            if not re.fullmatch(r"(?:[a-f0-9]{7,40}|PR#[0-9]+)", ref):
                raise SystemExit("Expected commit SHA or PR#number")
            args += ["--ref", ref]
    else:
        raise SystemExit("Unknown action")
    raise SystemExit(lease.main(args))

if __name__ == "__main__":
    main()
