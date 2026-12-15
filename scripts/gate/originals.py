"""Credential-free job. Rebuild admitted Lean sources separately from canonical code."""
import gzip
import json
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
from admission import path_ok, require, inspect_file
from policy import git


def export(record, dest, remote):
    head,fork=record["head"],record["fork"]
    require(all(re.fullmatch("[0-9a-f]{40}",v) for v in (head,fork)))
    with tempfile.TemporaryDirectory() as work:
        subprocess.run(["git","init","-q",work],check=True)
        repo=str(Path(work)/".git")
        git(repo,"fetch","-q","--no-tags",remote,head)
        git(repo,"merge-base","--is-ancestor",fork,head)
        paths=[]
        raw=git(repo,"diff","--raw","--no-abbrev","--no-renames","-z",fork,head).split(b"\0")[:-1]
        for meta,name in zip(raw[::2],raw[1::2]):
            p=name.decode()
            mode=meta.split()[1]
            require(path_ok(p) and mode in (b"100644",b"000000"))
            if p.endswith(".lean") and mode==b"100644":
                inspect_file(p,git(repo,"cat-file","blob",head+":"+p).decode())
                paths.append(p)
        require(paths and sorted(paths)==sorted(record["lean"]))
        # Only pinned upstream configuration may be run, even on historical submissions.
        sieve=any(p.startswith("optional/") for p in paths)
        files=["lakefile.toml","lean-toolchain","lake-manifest.json"]
        if sieve:
            files += ["optional/sieve/"+p for p in files]
        for p in files:
            require(git(repo,"cat-file","blob",head+":"+p)==(HERE.parents[1]/p).read_bytes())
        subprocess.run(["git","-C",work,"-c","core.hooksPath=/dev/null","checkout","-q","--detach",head],check=True)
        root=Path(work)/"optional/sieve" if sieve else Path(work)
        mods=[p.removeprefix("optional/sieve/")[:-5].replace("/",".") for p in paths]
        def lake(*args,stdout=subprocess.PIPE):
            return subprocess.run(["lake",*args],cwd=root,stdout=stdout,stderr=subprocess.PIPE,
                                  check=True,timeout=1800).stdout
        if sieve:
            lake("exe","cache","get")
        lake("build",*mods)
        names=lake("env","lean","--run",HERE/"ListDecls.lean","--claims",*mods).decode().splitlines()
        require(names and all(n and not n.startswith("-") for n in names))
        dest.with_suffix(".json").write_text(json.dumps(names))
        with tempfile.TemporaryFile() as tmp,gzip.open(dest.with_suffix(".gz"),"wb") as out:
            lake("env","leanexport",*mods,"--",*names,stdout=tmp)
            tmp.seek(0)
            shutil.copyfileobj(tmp,out)


if __name__=="__main__":
    out=Path("originals")
    out.mkdir()
    (out/"format").write_text("1")
    for path in sorted((HERE.parents[1]/"coordination/proofs").glob("*.json")):
        export(json.loads(path.read_text()),out/path.stem,"https://github.com/AnarchoSystems/Collatz.git")
