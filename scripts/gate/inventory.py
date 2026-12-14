"""Parse the pinned PR's changed Lean sources independently of the build."""
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "scripts/gate"))
from policy import git, allowed, PATH_RE

INDEX = "optional/sieve/Sieve.lean"
AUDITS = {"scripts/Audit.lean", "optional/sieve/Audit.lean"}


def collect(repo, base, head, directory):
    paths = git(repo, "diff", "--no-renames", "--name-only", "-z", base, head).split(b"\0")
    count = 0
    for raw in paths:
        path = raw.decode()
        if not path.endswith(".lean"):
            continue
        if not allowed(path) or not PATH_RE.fullmatch(path):
            raise ValueError("unexpected path")
        src = git(repo, "show", f"{head}:{path}").decode()
        if path in AUDITS or path == INDEX:
            old = git(repo, "show", f"{base}:{path}").decode()
            if not src.startswith(old) or not old.endswith("\n"):
                raise ValueError("only append imports and axiom checks to the indexes")
            pattern = (r"import Sieve\.[A-Za-z0-9_.]+" if path == INDEX else
                       r"(?:import (?:Collatz|obstructions|Sieve)\.|#print axioms )[A-Za-z0-9_'.]+")
            for line in src[len(old):].splitlines():
                if line.strip() and not re.fullmatch(pattern, line.strip()):
                    raise ValueError("unsupported audit or import change")
            continue
        module = path.removeprefix("optional/sieve/")[:-5].replace("/", ".")
        with (directory / module).open("x", encoding="utf-8") as f:
            f.write(src)
        count += 1
    return count


def inventory(repo, base, head):
    with tempfile.TemporaryDirectory() as tmp:
        directory = Path(tmp) / "sources"
        directory.mkdir()
        output = Path(tmp) / "names.json"
        if not collect(repo, base, head, directory):
            return []
        sieve = ROOT / "optional/sieve"
        subprocess.run(["lake", "exe", "cache", "get"], cwd=sieve, check=True)
        subprocess.run(["lake", "env", "lean", ROOT / "scripts/gate/Inventory.lean"],
                       env=dict(os.environ, INVENTORY_DIR=str(directory), INVENTORY_OUT=str(output)),
                       cwd=sieve, check=True)
        names = json.loads(output.read_text())
        if not names or len(set(names)) != len(names) or len(json.dumps(names)) > 60000:
            raise ValueError("empty, ambiguous or oversized declaration inventory")
        return names


if __name__ == "__main__":
    result = inventory(*sys.argv[1:])
    with open(os.environ["GITHUB_OUTPUT"], "a") as out:
        print("expected=" + json.dumps(result), file=out)
