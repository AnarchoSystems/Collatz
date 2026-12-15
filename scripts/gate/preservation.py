"""Compare kernel expressions, never source strings or model-supplied reference types."""
import gzip
import hashlib
import json
from pathlib import Path
import re
import tempfile

import comparator as cmp


def check(ok,reason):
    if not ok:
        raise cmp.ExportError(reason)


def theorem(ex,name):
    d=ex.decls.get(name)
    check(d and d["kind"]=="thm" and len(d["values"])==1 and
          cmp.classify(d["mask"])=="standard","missing or unproved preservation theorem")
    return d


def compare(original,current,claims,names,partial):
    """A bridge must actually apply the canonical result at its proof head.
    Reject arbitrary unused hypotheses, dead lets and independent reproofs.
    Keep old definitions available as compatibility layers when reorganizing.
    """
    mapped={c["original"]:c for c in claims}
    check(mapped and len(mapped)==len(claims) and mapped.keys()<=set(names),"empty or foreign mapping")
    if not partial:
        for name in names:
            if not re.search(r"\.eq_[0-9]+$",name):
                mapped.setdefault(name,dict(canonical=name,bridge=""))
    for name,c in mapped.items():
        src=theorem(original,name)
        target=c["canonical"]
        theorem(current,target)
        result=c["bridge"] or target
        dst=theorem(current,result)
        if c["bridge"]:
            check(result!=target,"self bridge")
            expr=current.exprs[dst["values"][0]]
            while expr[0]=="lam":
                expr=current.exprs[expr[2]]
            while expr[0]=="app":
                expr=current.exprs[expr[1]]
            check(expr[:2]==("const",target),"unused canonical theorem")
        check(src["lps"]==dst["lps"] and
              original.ehash(src["type"],{},{})==current.ehash(dst["type"],{},{}),
              "changed claim or hypotheses")
        # No unfolding via a renamed or redefined predicate, operation or instance.
        left=original.closure(name)-{name}
        right=current.closure(result)-{result}
        check(left==right,"changed statement dependencies")
        a,b,c1,c2={},{},{},{}
        for dep in left:
            check(original.dhash(dep,a,b)==current.dhash(dep,c1,c2),"changed definitional context")
    return len(mapped)


def verify(current,reference,nanoda):
    folder=Path(__file__).resolve().parents[2]/"coordination/proofs"
    count=0
    obligations=[]
    for manifest in sorted(folder.glob("*.json")):
        obligations.append(hashlib.sha256(manifest.read_bytes()).hexdigest())
        record=json.loads(manifest.read_text())
        data=Path("originals")/manifest.stem
        names=json.loads(data.with_suffix(".json").read_text())
        check(isinstance(names,list) and names and all(type(n) is str and n for n in names),
              "missing source inventory")
        with tempfile.TemporaryDirectory() as tmp:
            path=Path(tmp)/"source.ndjson"
            with gzip.open(data.with_suffix(".gz"),"rb") as f,path.open("wb") as out:
                while chunk:=f.read(1<<20):
                    check(out.tell()+len(chunk)<=6<<30,"oversize original")
                    out.write(chunk)
            ex=cmp.Export().parse(path)
            for name in cmp.STANDARD:
                if name in ex.decls:
                    check(ex.fingerprint(name)[0]==reference["fingerprints"][name],"altered axiom")
            if "complete_with" in record:
                claims=list(record["claims"])
                needed=set(record["complete_with"])
                for prior in folder.glob("*.json"):
                    if hashlib.sha256(prior.read_bytes()).hexdigest() in needed:
                        prev=json.loads(prior.read_text())
                        check(all(prev[k]==record[k] for k in ("head","input","fork","lean","number")),
                              "unrelated package manifest")
                        claims.extend(prev["claims"])
                        needed.remove(hashlib.sha256(prior.read_bytes()).hexdigest())
                check(not needed,"missing package manifest")
                compare(ex,current,claims,names,False)
            count+=compare(ex,current,record["claims"],names,record["partial"])
            check(cmp.replay_export(str(path),nanoda)["ok"],"original kernel replay failed")
    return count,hashlib.sha256(json.dumps(sorted(obligations),separators=(",",":")).encode()).hexdigest()
