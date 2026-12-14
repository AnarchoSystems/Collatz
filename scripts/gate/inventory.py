"""Replay pinned source in a separate disposable job against base dependencies."""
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
        if not re.fullmatch(r"(Collatz|obstructions|Sieve)(?:\.[A-Za-z_][A-Za-z0-9_]*)+", module) or "." in path[:-5]:
            raise ValueError("ambiguous module path")
        with (directory / module).open("x", encoding="utf-8") as f:
            f.write(src)
        count += 1
    return count


GATE = ROOT / "scripts/gate"


def dependencies(mod, imports, root):
    if not isinstance(imports, list) or len(imports) > 40:
        raise ValueError("invalid import list")
    targets = []
    for name in imports:
        if not re.fullmatch(r"[A-Za-z_][A-Za-z0-9_]*(?:\.[A-Za-z_][A-Za-z0-9_]*)*", name):
            raise ValueError("noncanonical import")
        prefix = name.split(".")[0]
        if prefix in ("Init", "Std"):
            continue
        if mod.startswith("Sieve.") and prefix == "Mathlib":
            continue
        if prefix not in ("Collatz", "obstructions", "Sieve") or name in (mod, "Sieve"):
            raise ValueError("unsupported dependency")
        package = root / "optional/sieve" if prefix == "Sieve" else root
        if not (package / (name.replace(".", "/") + ".lean")).is_file():
            raise ValueError("dependency absent from main")
        targets.append("+" + name)
    return targets


def replay(source, output):
    mod = source.name
    sieve = mod.startswith("Sieve.")
    cwd = ROOT / "optional/sieve" if sieve else ROOT
    cmd = ["lean", "--run", GATE / "Inventory.lean", source, mod, GATE / "syntax.txt"]
    imports = json.loads(subprocess.check_output(cmd + ["-"], cwd=cwd))
    targets = dependencies(mod, imports, ROOT)
    if sieve:
        subprocess.run(["lake", "exe", "cache", "get"], cwd=cwd, check=True)
    if targets:
        subprocess.run(["lake", "build", *targets], cwd=cwd, check=True)
    subprocess.run(["lake", "env", *cmd, output], cwd=cwd, check=True)


def inventory(repo, base, head):
    with tempfile.TemporaryDirectory() as tmp:
        directory = Path(tmp) / "sources"
        directory.mkdir()
        output = Path(tmp) / "names.json"
        count = collect(repo, base, head, directory)
        if not count:
            return []
        if count != 1:
            raise ValueError("split dependent changes into one research module per PR")
        replay(next(directory.iterdir()), output)
        names = json.loads(output.read_text())
        if not names or len(set(names)) != len(names) or len(json.dumps(names)) > 60000:
            raise ValueError("empty, ambiguous or oversized declaration inventory")
        return names


if __name__ == "__main__":
    try:
        result = inventory(*sys.argv[1:])
    except (ValueError, subprocess.CalledProcessError) as error:
        # Installation, cache and dependency failures are inconclusive.
        if isinstance(error, ValueError) or (error.returncode == 1 and
                "Inventory.lean" in " ".join(map(str, error.cmd))):
            with open(os.environ["GITHUB_OUTPUT"], "a") as out:
                print("rejected=true", file=out)
        raise
    with open(os.environ["GITHUB_OUTPUT"], "a") as out:
        print("expected=" + json.dumps(result), file=out)
