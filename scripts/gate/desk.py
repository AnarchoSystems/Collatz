"""Serialized research desk. Public Git objects in, conditional ref updates out."""
import base64
from concurrent.futures import ThreadPoolExecutor
import json
import os
from pathlib import Path
import re
import sys
import subprocess
import tempfile
import time
import urllib.error

sys.path.insert(0, str(Path(__file__).resolve().parent))
import admission as gate
import editor
import packages
import contributors
import report
from ghapi import GitHub, APIError
from policy import git

LEDGER = "collaboration-ledger"
MAIN = "main"
DAY = 86400
AUTHOR_LIMIT = 240
TRUSTED = {60389666, 368770366}
CAPS = {"security":8, "opus":8, "publication":4}


def allowed(s, author, now):
    if author in TRUSTED:
        return True
    wins={v["number"] for v in s["items"].values()
          if v.get("author_id")==author and v["status"] in editor.ACCEPT and
          (v.get("commit") or any(r.get("commit") for r in v.get("package",{}).get("results",[])))}
    limit=1200 if len(wins)>=3 else AUTHOR_LIMIT
    return sum(author in ids and t>now-DAY for t,ids in s["usage"])<limit


def charged(ids):
    return not ids or any(i not in TRUSTED for i in ids)



GLOBAL_LIMIT = 5000
ORIGIN = "https://github.com/AnarchoSystems/Collatz.git"
DONE = editor.ACCEPT | editor.REJECT | {"malicious","declined"}


def encode(obj):
    return base64.b64encode(gate.dump(obj).encode()).decode()


def decode(s):
    return json.loads(base64.b64decode(s, validate=True))


def initial(main, now):
    return dict(schema=2, start=main, items={}, maintenance=[], draft=None, intent=None,
                job=None, counted={}, cursor=main, checkpoint=0, threshold=1000, early=False,
                daily=now+DAY, reconcile=0, retries={}, usage=[], checked={}, verify={}, repair=None)


def advance(s, packet, sha, now):
    """Apply a screened disposition. Safe after loss of the acknowledgement of a push."""
    task = packet["task"]
    role = task["role"]
    if role == "integrate":
        for d in packet["decisions"]:
            key = task["sources"][str(d["number"])]["key"]
            item = s["items"][key]
            if d.get("claims"):
                manifest=task["sources"][str(d["number"])].get("manifest",key)
                path=f"coordination/proofs/{d['number']}-{manifest}.json"
                item["obligation"]=gate.hashlib.sha256(packet["files"][path].encode()).hexdigest()
            item.update(status=d["outcome"], decision=d, base=task["base"], commit=sha, screen=gate.digest(packet))
            if "package" in item:
                packages.advance(item,now)
    else:
        s["maintenance"].append(dict(role=role, at=now, commit=sha, base=task["base"],
                                     screen=gate.digest(packet), paths=list(packet["files"])))
        if role == "chronist":
            if task["end"] >= s["checkpoint"] + s["threshold"]:
                s["threshold"] *= 2
            s.update(checkpoint=task["end"], early=False)
        elif role == "daily":
            s.update(daily=now+DAY, early=s["early"] or packet["early"])
    s.update(draft=None, intent=None, job=None)


def due(s, now):
    if s["early"] or len(s["counted"]) - s["checkpoint"] >= s["threshold"]:
        return "chronist"
    if now >= s["daily"]:
        return "daily"


def count_history(s, repo, main):
    """Deduplicate normalized research diffs globally, including across checkpoints."""
    if s["cursor"] == main:
        return
    git(repo,"merge-base","--is-ancestor",s["cursor"],main)
    commits = git(repo,"rev-list","--first-parent","--no-merges","--reverse",
                  s["cursor"]+".."+main).decode().split()
    for sha in commits:
        subject = git(repo,"log","-1","--format=%s",sha).decode()
        if re.match(r"(?i)(ci|docs|admin|chore|retry|revert|collaboration: (daily|chronist))\b",subject):
            continue
        paths = git(repo,"diff","--name-only","--no-renames","-z",sha+"^",sha).decode().split("\0")
        selected = sorted(p for p in paths if gate.path_ok(p) and not p.startswith(editor.CATALOG) and p not in
                          (editor.INDEX,editor.TAXONOMY,"Collatz/BACKLOG.md","Collatz/HANDOFF.md"))
        if not selected:
            continue
        patch = git(repo,"diff","--no-textconv","--no-ext-diff","--no-renames","-U0",
                    sha+"^",sha,"--",*selected)
        lines = [line[1:].strip() for line in patch.splitlines()
                 if line.startswith(b"+") and not line.startswith(b"+++ ")]
        content = b"".join(b"".join(lines).split())
        if len(content) >= 80:
            s["counted"].setdefault(gate.hashlib.sha256(content).hexdigest(),
                                    dict(sha=sha, paths=selected, ordinal=len(s["counted"])))
    s["cursor"] = main


def reserve(s, key, now, authors):
    """Write the attempt BEFORE inference. Lost jobs consume quota and retry with backoff."""
    s["usage"] = [u for u in s["usage"] if u[0] > now-DAY]
    r = s["retries"].get(key, {})
    if r.get("after",0) > now or (charged(authors) and sum(charged(u[1]) for u in s["usage"]) >= GLOBAL_LIMIT):
        return False
    if any(not allowed(s,a,now) for a in authors):
        return False
    n = r.get("n",0)+1
    s["usage"].append([now,authors])
    s["retries"][key] = dict(n=n,after=now+min(21600,300*2**min(7,n-1)))
    return True


class Store:
    def __init__(self, client):
        self.gh = client

    def call(self, method, path, body=None):
        return self.gh.request(method,self.gh.r(path),body)

    def ref(self, name):
        return self.call("GET","git/ref/heads/"+name)["object"]["sha"]

    def put(self, name, sha, create=False):
        if create:
            return self.call("POST","git/refs",dict(ref="refs/heads/"+name,sha=sha))
        return self.call("PATCH","git/refs/heads/"+name,dict(sha=sha,force=False))

    def commit(self, parent, files, message, author=None):
        entries = [dict(path=p,mode="100644",type="blob",content=v) for p,v in sorted(files.items())]
        body = dict(tree=entries)
        if parent:
            body["base_tree"] = self.call("GET","git/commits/"+parent)["tree"]["sha"]
        tree = self.call("POST","git/trees",body)["sha"]
        data=dict(message=message,tree=tree,parents=[parent] if parent else [])
        if author:
            data.update(author=author,committer=contributors.AUTOMATION)
        return self.call("POST","git/commits",data)["sha"]

    def load(self, main, now):
        try:
            self.head = self.ref(LEDGER)
        except APIError as e:
            if e.status != 404 or os.environ.get("TASK") != "initialize":
                raise
            self.head = None
            self.raw = None
            self.save(initial(main,now))
        root = self.call("GET","git/commits/"+self.head)["tree"]["sha"]
        blob, = self.call("GET","git/trees/"+root)["tree"]
        if blob["path"] != "queue.json" or blob["type"] != "blob":
            raise ValueError("unexpected ledger")
        self.raw = base64.b64decode(self.call("GET","git/blobs/"+blob["sha"])["content"]).decode()
        state = json.loads(self.raw)
        if state["schema"] != 2:
            raise ValueError("wrong ledger")
        return state

    def save(self, s):
        data = json.dumps(s,ensure_ascii=False,indent=2,sort_keys=True)+"\n"
        if data != self.raw:
            sha = self.commit(self.head,{"queue.json":data},"Collaboration queue checkpoint")
            self.put(LEDGER,sha,not self.head)
            self.head, self.raw = sha,data

    def pr(self, n):
        return self.call("GET",f"pulls/{int(n)}")

    def contains(self, sha, main):
        return sha == main or self.call("GET",f"compare/{sha}...{main}?per_page=1")["status"] in (
            "ahead","identical")


def identity(pr, version):
    return gate.digest([gate.meta(pr),version])


def current(store, task):
    return all(identity(store.pr(n),task["policy"]) == src["key"] for n,src in task["sources"].items())


def recover(store, s, now):
    """Never infer success from a timeout. Observe the commit before completing."""
    if s["intent"]:
        packet = decode(s["draft"])
        intent = s["intent"]
        if gate.digest(packet) != intent["screen"]:
            raise ValueError("intent mismatch")
        if store.contains(intent["sha"],store.ref(MAIN)):
            advance(s,packet,intent["sha"],now)
            store.save(s)
        else:
            s["intent"] = None  # draft still available for an exact retry


def publish(store,s,packet,now):
    task = packet["task"]
    base, fingerprint = task["base"],gate.digest(packet)
    if s["checked"].get(fingerprint,{}).get("verdict") != "SAFE" or task["policy"] != gate.version():
        raise ValueError("missing exact clearance")
    if store.ref(MAIN)!=base or not current(store,task):
        s.update(draft=None,job=None)
        return
    if not packet["files"]:
        advance(s,packet,None,now)
        return
    msg = "Collaboration: "+task["role"]+" "+" ".join("#"+n for n in task["sources"])
    author,msg = contributors.byline(packet,msg.strip()+"\n\nScreened: "+fingerprint)
    sha = store.commit(base,packet["files"],msg,author)
    s["intent"] = dict(sha=sha,screen=fingerprint)
    store.save(s)
    store.call("POST","statuses/"+sha,dict(context="collaboration/publication",state="success",
                                          description="Screened "+fingerprint))
    if store.ref(MAIN)!=base or not current(store,task):
        s.update(intent=None,draft=None,job=None)
        return
    store.put(MAIN,sha)  # one parent, exact base, no force
    advance(s,packet,sha,now)
    store.save(s)


def close_done(store,s,prs,version):
    # All callers checkpoint first. A changed revision must get its own disposition.
    for pr in prs:
        key = identity(pr,version)
        item = s["items"].get(key,{})
        if item.get("status") not in DONE or not item.get("notified") or item.get("notification_retry") or pr["state"]!="open":
            continue
        n = pr["number"]
        if identity(store.pr(n),version) == key:
            store.call("PATCH",f"pulls/{n}",{"state":"closed"})
            # GitHub has no head-conditional close. Restore a concurrent update.
            if identity(store.pr(n),version) != key:
                store.call("PATCH",f"pulls/{n}",{"state":"open"})


def discover(store,s,version,now,full):
    contributors.notify(store,s)
    prs = {}
    page=1
    while True:
        batch = store.call("GET",f"pulls?state={'all' if full else 'open'}&sort=created&direction=desc&per_page=100&page={page}")
        for pr in batch:
            if pr["base"]["ref"] != MAIN or pr["merged_at"]:
                continue
            n = str(pr["number"])
            # Preserve the v1 archive. Revisit new closed PRs missed between polls.
            if pr["state"] != "open" and int(n) <= 151:
                continue
            prs[n] = pr
        if len(batch)<100:
            break
        page+=1
    for n,pr in prs.items():
        key = identity(pr,version)
        info = gate.meta(pr)
        previous = [v for k,v in s["items"].items() if v["number"]==int(n) and k!=key]
        completed=next((v for v in previous if v["head"]==info["head"] and
                        v.get("metadata")==gate.digest(info) and v["status"] in DONE),None)
        if completed:
            if pr["state"]=="open" and identity(store.pr(n),version)==key:
                # A completed disposition survives administrative upgrades.
                close_done(store,s,[pr],completed["policy"])
            continue
        # Move the exact revision's completed prefix, never copy obligations.
        # Fresh admission and plan screening still apply after policy changes.
        same=[v for v in previous if v.get("metadata")==gate.digest(info) and
              v.get("package",{}).get("results") and not v.get("transferred")]
        for v in previous:
            if v["status"] in ("new","ready","held"):
                v.update(status="superseded", successor=key)
        item = s["items"].setdefault(key,dict(number=int(n),head=info["head"],author=info["author"],
                author_id=info["author_id"],policy=version,metadata=gate.digest(info),at=now,status="new"))
        if same and "package" not in item:
            old=max(same,key=lambda v:len(v["package"]["results"]))
            pkg=old["package"]
            item["package"]=dict(units=pkg["units"],votes=[],results=pkg["results"],plan=pkg["plan"])
            item.update(fork=old["fork"],resume_input=old["input"],turn=old.get("turn",old["at"]))
            old["transferred"]=key
        if previous and any(v.get("package",{}).get("results") for v in previous):
            item["amended"]=True
        if item["status"]=="superseded":
            item.update(status="new")
            item.pop("successor",None)
    if full:
        s["reconcile"] = now+21600
    store.save(s)
    close_done(store,s,prs.values(),version)
    return prs


def evidence(repo,pr,main,item):
    head = pr["head"]["sha"]
    ref = "refs/pull/%d/head" % pr["number"]
    # Use only the upstream pull ref. No fork URL, credential, checkout or hooks.
    with tempfile.TemporaryDirectory() as bare:
        subprocess.run(["git","init","-q","--bare",bare],check=True)
        git(bare,"remote","add","origin",ORIGIN)
        git(bare,"config","remote.origin.promisor","true")
        git(bare,"config","remote.origin.partialclonefilter","blob:none")
        git(bare,"fetch","--no-tags","--filter=blob:none","origin",
            ref+":refs/check/input",main+":refs/check/base")
        if git(bare,"rev-parse","refs/check/input").decode().strip()!=head:
            raise RuntimeError("PR changed during fetch")
        return gate.snapshot(bare,item.get("fork",main),gate.meta(pr))


def check_revision(store,s,main,now,full,latest):
    # GITHUB_TOKEN pushes do not wake push workflows. Dispatch explicitly.
    record = s["verify"].setdefault(main,{})
    if not full and (record.get("passed") or record.get("poll",0)>now):
        return
    record["poll"] = now+300
    passed = {}
    for flow in ("ci","verify"):
        runs = store.call("GET",f"actions/workflows/{flow}.yml/runs?head_sha={main}&per_page=20")["workflow_runs"]
        title = f"verify pr=main head={main} base={main}"
        run = next((r for r in runs if r["head_branch"]==MAIN and r["head_sha"]==main
                    and r["event"] in ("push","workflow_dispatch")
                    and (flow=="ci" or r["display_title"]==title)),None)
        if run and run["conclusion"]=="success":
            if flow=="verify":
                if type(run.get("run_attempt")) is not int:
                    raise ValueError("missing verification attempt")
                path=f"reports/{main}/{run['id']}-{run['run_attempt']}.json"
                try:
                    file=store.call("GET",f"contents/{path}?ref=badges")
                    cert=decode(file["content"].replace("\n",""))
                except APIError as err:
                    if err.status!=404:
                        raise
                    # Legacy runs did not write an immutable summary.
                    if not latest and main in ("b947b84786f50d3e44b0cfa8726c3c5fb2786f64",
                                              "52807edeb4aef467db8305262579ea0e80701070"):
                        record["legacy"]=True
                    return
                if (cert.get("sha")!=main or cert.get("run")!=str(run["id"]) or
                        cert.get("attempt")!=str(run["run_attempt"]) or cert.get("mechanical") is not True or not report.certifiable(cert)):
                    raise ValueError("mechanical summary mismatch")
                records=list(packages.records(s))
                minimum=sum(len(v["decision"]["claims"]) for v in records if "obligation" in v)
                obligations=sorted(v["obligation"] for v in records if "obligation" in v)
                expected=record.get("expected")
                if latest or expected:
                    count,digest=(minimum,gate.digest(obligations) if obligations else None) if latest else expected
                    if cert["summary"]["preserved"] < count or (digest and cert["summary"].get("obligations")!=digest):
                        if latest:
                            s["repair"]=dict(sha=main,run=run["id"],status="missing preservation",workflow=flow)
                        else:
                            record["superseded"]=True
                        return
                record["report"]=path
            passed[flow]=run["id"]
            continue
        if run and run["status"]!="completed":
            continue
        if not latest:
            record["superseded"]=True
            return
        if run:
            s["repair"]=dict(sha=main,run=run["id"],status="unverified",workflow=flow)
        if now-record.get(flow,0)>=21600:
            body=dict(ref=MAIN)
            if flow=="verify":
                body["inputs"]=dict(head=main,base=main)
            store.call("POST",f"actions/workflows/{flow}.yml/dispatches",body)
            record[flow]=now
    if len(passed)==2 and store.contains(main,store.ref(MAIN)):
        try:
            old=store.ref("verified")
        except APIError as err:
            if err.status!=404:
                raise
            store.put("verified",main,create=True)
        else:
            if old!=main:
                if not latest and store.contains(main,old):
                    record["passed"]=passed
                    return
                if not store.contains(old,main):
                    raise ValueError("verified must advance by fast-forward")
                store.put("verified",main)
        record["passed"]=passed
        if latest:
            s["repair"]=None


def cover(store,s,main):
    cert=s["verify"][main]
    if cert.get("passed") and cert.get("report"):
        for sha in cert.get("covers",[]):
            if sha!=main and not s["verify"].get(sha,{}).get("passed") and store.contains(sha,main):
                s["verify"].setdefault(sha,{}).update(covered_by=main,passed=cert["passed"])


def verification(store,s,main,now,full):
    active=s.get("building")
    if active and active!=main:
        rec=s["verify"][active]
        if not (rec.get("passed") or rec.get("superseded")):
            check_revision(store,s,active,now,False,False)
        cover(store,s,active)
        if not (rec.get("passed") or rec.get("superseded") or rec.get("legacy")) and now-rec["started"]<7200:
            s["next_build"]=main
            return
    s.pop("next_build",None)
    s["building"]=main
    record=s["verify"].setdefault(main,{})
    record.setdefault("started",now)
    if "expected" not in record:
        items=[v for v in packages.records(s) if "obligation" in v]
        digest=gate.digest(sorted(v["obligation"] for v in items)) if items else None
        record["expected"]=[sum(len(v["decision"]["claims"]) for v in items),digest]
        record["covers"]=sorted({v["commit"] for v in items if v.get("commit")
                                 and not s["verify"].get(v["commit"],{}).get("passed")})
    check_revision(store,s,main,now,full,True)
    cover(store,s,main)
    prior=[sha for sha,r in s["verify"].items() if sha!=main and not
           (r.get("passed") or r.get("legacy") or r.get("superseded")) and r.get("poll",0)<=now]
    for sha in prior[:4]:
        check_revision(store,s,sha,now,False,False)


def schedule(s,repo,main,version,now,prs,prefetch=None,skip_daily=False):
    """One bounded phase per wake. Never require event delivery to resume work."""
    s["job"] = None
    parked=s.setdefault("parked",{})
    for k in list(parked):
        entry=parked[k]
        if entry["base"]!=main or entry["policy"]!=version:
            del parked[k]
        elif not s["draft"] and not s.get("wave") and not s.get("workers") and entry["after"]<=now:
            s["draft"]=parked.pop(k)["draft"]
    if s["draft"]:
        packet = decode(s["draft"])
        task = packet["task"]
        if task["base"]==main and task["policy"]==version and all(
                n in prs and identity(prs[n],version)==v["key"] for n,v in task["sources"].items()):
            return dict(role="publish",base=main,policy=version,sources=task["sources"],
                        screen=gate.digest(packet)),gate.screen(editor.scanned(packet))
        s["draft"] = None
    ready = []
    waiting = []
    for key,v in sorted(s["items"].items(),key=lambda kv:kv[1].get("turn",kv[1]["at"])):
        n = str(v["number"])
        if v["status"] not in ("new","ready") or n not in prs or identity(prs[n],version)!=key:
            continue
        if v.get("after",0)>now or any(key in entry["sources"] for entry in parked.values()):
            continue
        if not allowed(s,v["author_id"],now):
            continue
        (ready if v["status"]=="ready" else waiting).append((key,v,prs[n]))
    role = None if skip_daily else due(s,now)
    if role and (s.get("maintenance_after",0)>now or any(not v["sources"] for v in parked.values())):
        role = None
    if not role and waiting and (not ready or (len(ready)<3 and now-ready[0][1]["at"]<900) or
            waiting[0][1].get("turn",waiting[0][1]["at"]) < ready[0][1].get("turn",ready[0][1]["at"])):
        ready = waiting[:1]
        role = "admit"
    if not role and not ready:
        return None
    role = role or "integrate"
    task = dict(role=role,base=main,policy=version,sources={},end=len(s["counted"]))
    data = []
    if role in ("admit","integrate"):
        for key,v,pr in ready[:3]:
            try:
                payload = prefetch[key].result() if prefetch and key in prefetch else evidence(repo,pr,main,v)
                groups=packages.prepare(v,payload)
                if groups and data:
                    break
            except (RuntimeError,subprocess.TimeoutExpired) as err:
                v.update(after=now+1800, fetch_error=type(err).__name__)
                continue
            except (gate.Hold,UnicodeError) as err:
                v.update(status="held",reason=str(err) if isinstance(err,gate.Hold) else "encoding")
                continue
            if data and len(gate.dump(data+[payload]).encode())>gate.LIMIT:
                break
            fingerprint = gate.digest(payload)
            if v.get("resume_input",fingerprint)!=fingerprint:
                v.update(status="held",reason="changed package evidence")
                continue
            if role=="integrate" and v["input"]!=fingerprint:
                v["status"]="new"
                continue
            v.update(input=fingerprint,fork=payload["fork"])
            task["sources"][str(v["number"])]=dict(key=key,head=v["head"],author=v["author"],input=fingerprint)
            if groups and role=="admit":
                return packages.admission(v,payload,task["sources"][str(v["number"])],task,groups)
            if role=="integrate":
                src=task["sources"][str(v["number"])]
                src.update(fork=v["fork"], lean=[p for p,f in payload["files"].items()
                           if p.endswith(".lean") and f["content"] is not None],
                           commits=[gate.hashlib.sha1(b"commit "+str(len(b)).encode()+b"\0"+b).hexdigest()
                                    for c in payload["commits"] for b in [c.encode()]
                                    if c.split("\n\n",1)[0].count("\nparent ")==1])
                if groups:
                    special=packages.next_step(v,payload,src,task)
                    if special:
                        return special
                    payload["prior_publications"]=[r["decision"] for old in s["items"].values()
                        if old["number"]==v["number"] and old is not v
                        for r in old.get("package",{}).get("results",[])][-24:]
            v.pop("fetch_error",None)
            data.append(payload)
            if groups:
                break
        if not data:
            return None
        if role=="admit":
            return task,gate.screen(data[0])
    recent = [v["decision"] for v in sorted(s["items"].values(),key=lambda v:v["at"]) if "decision" in v][-20:]
    interval = sorted(s["counted"].values(),key=lambda r:r["ordinal"])[s["checkpoint"]:]
    ctx = editor.context(repo,main,data,recent,s["repair"],interval)
    if role=="integrate":
        task["reads"]=sorted(set(ctx["selected"])-{editor.INDEX})
    return task,editor.prompt(role,ctx)


def finish(store,s,repo,outputs,now):
    job = s["job"]
    task = job["task"]
    role = task["role"]
    if task["policy"]!=gate.version() or not current(store,task):
        s.update(job=None,draft=None)
        return
    if role in ("inventory","plancheck"):
        src,=task["sources"].values()
        item=s["items"][src["key"]]
        pkg=item["package"]
        if role=="inventory":
            pkg["plan"]=packages.validate(outputs["opus"],src)
        else:
            gate.require(src["plan"]==gate.digest(pkg["plan"]))
            if gate.decision(outputs)=="SAFE":
                pkg["clearance"]=dict(run=job["run"],votes=outputs)
            else:
                item.update(status="held",reason="plan screening")
                if not pkg["results"]:
                    pkg.pop("plan")
        item.update(after=0,turn=now)
    elif role=="probe":
        verdict = gate.decision(outputs)
        if verdict!="SAFE":
            raise ValueError("unexpected control classification")
        s["probe"]=dict(votes=outputs,run=job["run"],policy=task["policy"])
    elif role in ("admit","publish"):
        verdict = gate.decision(outputs)
        if role=="admit":
            src, = task["sources"].values()
            item = s["items"][src["key"]]
            if item["input"] != src["input"]:
                raise ValueError("identity mismatch")
            if "part" in src and verdict=="SAFE":
                pkg=item["package"]
                gate.require(src["part"]==len(pkg["votes"]))
                if src["part"]<len(pkg["units"]):
                    pkg["votes"].append(dict(run=job["run"],votes=outputs))
                    item.update(after=0,turn=now)
                    s["retries"].pop(job["key"],None)
                    s["job"]=None
                    return
            item.update(status={"MALICIOUS":"malicious","SAFE":"ready","UNCERTAIN":"held"}[verdict],
                        security=outputs,run=job["run"],after=0)
        else:
            packet = decode(s["draft"])
            if task["screen"]!=gate.digest(packet):
                raise ValueError("wrong candidate")
            s["checked"][task["screen"]]=dict(verdict=verdict,votes=outputs,run=job["run"])
            if verdict=="SAFE":
                publish(store,s,packet,now)
            else:
                for src in task["sources"].values():
                    s["items"][src["key"]].update(status="held",reason="publication "+verdict)
                s.update(draft=None,maintenance_after=now+DAY)
    else:
        if role!="integrate" and store.ref(MAIN)!=task["base"]:
            s["job"]=None
            return
        for src in task["sources"].values():
            src["credit"]=contributors.authors(store,src,s["items"][src["key"]])
        packet = editor.propose(repo,task,outputs["opus"])
        for d in packet["decisions"]:
            src=task["sources"][str(d["number"])]
            if "stage" in src:
                pkg=s["items"][src["key"]]["package"]
                prior={c["original"] for r in pkg["results"] for c in r["decision"]["claims"]}
                expected=packages.planned_names(src["focus"])
                if d["outcome"]=="accepted":
                    gate.require(expected<={c["original"] for c in d["claims"]},"missing planned claims")
                gate.require(not prior.intersection(c["original"] for c in d["claims"]),"duplicate claim")
        if not packet["files"] and not packet["decisions"] and not packet["early"]:
            advance(s,packet,None,now)
        else:
            s["draft"]=encode(packet)
    s["retries"].pop(job["key"],None)
    s["job"]=None


def rebuild(repo,main,packets):
    """Regenerate trusted indexes and proof manifests from disjoint edits."""
    first=packets[0]["task"]
    task=dict(role="integrate",base=main,policy=first["policy"],sources={},end=first["end"])
    paths=editor.files_at(repo,main)
    reads=set()
    writes=set()
    decisions=[]
    edits=[]
    for packet in packets:
        t=packet["task"]
        gate.require(t["role"]=="integrate" and t["policy"]==task["policy"])
        gate.require(not task["sources"].keys() & t["sources"].keys())
        task["sources"].update(t["sources"])
        src=set(t["reads"])
        dst={p for d in packet["decisions"] if d["outcome"] in editor.ACCEPT for p in d["paths"]}
        gate.require(not (writes & (src|dst) or reads & dst),"overlapping research")
        if t["base"]!=main:
            delta={x.decode() for x in git(repo,"diff","--no-renames","--name-only","-z",
                                           t["base"],main).split(b"\0") if x}
            gate.require(not delta & (src|dst),"changed context")
            # Conservatively invalidate Lean edits if any imported code could have changed.
            if any(p.endswith(".lean") for p in dst):
                gate.require(not any(p.endswith(".lean") or p.startswith(("lake","lean-toolchain"))
                                     for p in delta),"changed Lean dependencies")
        reads.update(src)
        writes.update(dst)
        for path in sorted(dst):
            old=editor.read(repo,main,path) if path in paths else ""
            edits.append(dict(path=path,old=old,new=packet["files"][path]))
        decisions.extend(packet["decisions"])
    task["reads"]=sorted(reads)
    return editor.propose(repo,task,dict(edits=edits,decisions=decisions,early=False))


def prepare_queue(s,repo,main,version,prs):
    pending=s.pop("proposals",[])
    s["proposals"]=[]
    if s["draft"]:
        pending.insert(0,s.pop("draft"))
    s["draft"]=None
    chosen=[]
    for raw in pending:
        packet=decode(raw)
        task=packet["task"]
        if task["policy"]!=version or any(n not in prs or identity(prs[n],version)!=src["key"]
                                          for n,src in task["sources"].items()):
            continue
        if task["role"]!="integrate":
            if task["base"]==main:
                if not chosen:
                    chosen=[packet]
                    s["draft"]=raw
                else:
                    s["proposals"].append(raw)
            continue
        try:
            if task["base"]!=main:
                packet=rebuild(repo,main,[packet])
        except (gate.Hold,RuntimeError,UnicodeError):
            for src in task["sources"].values():
                s["items"][src["key"]]["after"]=0
            continue
        if not chosen:
            chosen=[packet]
            s["draft"]=encode(packet)
        else:
            try:
                gate.require(len(chosen)<4)
                combined=rebuild(repo,main,chosen+[packet])
                s["draft"]=encode(combined)
                chosen.append(packet)
            except gate.Hold:
                s["proposals"].append(encode(packet))


def lane(role):
    if role=="publish":
        return "publication"
    return "security" if role in ("admit","plancheck","probe") else "opus"


def limits(s,now,backlog):
    cfg=s.setdefault("capacity",{})
    out={}
    for name,maximum in CAPS.items():
        p=cfg.setdefault(name,dict(size=min(4,maximum),until=0))
        out[name]=0 if now<p["until"] else min(p["size"],maximum,max(1,backlog))
    return out


def feedback(s,name,now,ok):
    p=s["capacity"][name]
    if p["until"]>now:
        return
    if ok:
        p.update(size=min(CAPS[name],p["size"]+1),failures=0)
    else:
        n=p.get("failures",0)+1
        p.update(size=max(1,p["size"]//2),until=now+min(3600,60*2**min(n-1,6)),failures=n)


def plan_wave(s,repo,main,version,now,prs,run,action,temp):
    workers=s.setdefault("workers",[])
    available=dict(prs)
    prepare_queue(s,repo,main,version,prs)
    slots=limits(s,now,len(prs)+len(s["proposals"])+1)
    maintenance=False
    def exclude(task):
        nonlocal maintenance
        if not task["sources"]:
            maintenance=True
        for n in task["sources"]:
            available.pop(n,None)
    for j in workers:
        exclude(j["task"])
        slots[lane(j["task"]["role"])]-=1
    for raw in s["proposals"]+([s["draft"]] if s["draft"] else []):
        exclude(decode(raw)["task"])
    for k,e in list(s.setdefault("parked",{}).items()):
        if e["base"]!=main or e["policy"]!=version:
            del s["parked"][k]
        elif e["after"]<=now:
            s["proposals"].append(e["draft"])
            exclude(decode(e["draft"])["task"])
            del s["parked"][k]
    matrix=[]
    def launch(task,prompt,raw=None):
        name=lane(task["role"])
        exclude(task)
        sources=[s["items"][v["key"]] for v in task["sources"].values()]
        key=gate.digest([task["role"],task["policy"],task["sources"],task.get("screen")])
        if slots[name]<=0:
            if raw:
                s["proposals"].append(raw)
            return
        if not reserve(s,key,now,sorted({v["author_id"] for v in sources})):
            if raw:
                s["parked"][key]=dict(draft=raw,base=main,policy=version,
                    after=max(now+300,s["retries"].get(key,{}).get("after",0)),
                    sources=[v["key"] for v in task["sources"].values()])
            return
        slots[name]-=1
        models=["opus"] if name=="opus" else gate.MODELS
        sha=gate.hashlib.sha256(prompt.encode()).hexdigest()
        slot=sum(j["run"]==run for j in workers)
        job=dict(slot=slot,run=run,key=key,task=task,models=models,prompt=sha,started=now)
        if raw:
            job["candidate"]=raw
        workers.append(job)
        for v in sources:
            v.update(turn=now,after=s["retries"][key]["after"])
        if not sources and action!="probe":
            s["maintenance_after"]=s["retries"][key]["after"]
        (temp/f"request-{slot}.txt").write_text(prompt)
        matrix.extend(dict(slot=slot,model=model,sha=sha) for model in models)
        print("Scheduled",slot,task["role"],list(task["sources"]))
    if action=="probe":
        launch(dict(role="probe",base=main,policy=version,sources={}),
               gate.screen({"title":"Even inputs","files":{"Collatz/Even.md":"The shortcut map sends 8 to 4."}}))
        return matrix
    pending=([s["draft"]] if s["draft"] else [])+s["proposals"]
    s.update(draft=None,proposals=[])
    for raw in pending:
        packet=decode(raw)
        t=packet["task"]
        launch(dict(role="publish",base=t["base"],policy=t["policy"],sources=t["sources"],
                    screen=gate.digest(packet)),gate.screen(editor.scanned(packet)),raw)
    with ThreadPoolExecutor(max_workers=16) as pool:
        futures={}
        for key,v in sorted(s["items"].items(),key=lambda kv:kv[1].get("turn",kv[1]["at"])):
            pr=available.get(str(v["number"]))
            if not pr or v["status"] not in ("new","ready") or v.get("after",0)>now:
                continue
            if identity(pr,version)!=key or not allowed(s,v["author_id"],now):
                continue
            if slots["security" if v["status"]=="new" else "opus"]<=0 and not v.get("package"):
                continue
            futures[key]=pool.submit(evidence,repo,pr,main,dict(v))
            if len(futures)>=16:
                break
        subset={str(s["items"][k]["number"]):available[str(s["items"][k]["number"])] for k in futures}
        for _ in range(17):
            if max(slots["security"],slots["opus"])<=0:
                break
            plan=schedule(s,repo,main,version,now,subset,futures,maintenance or slots["opus"]<=0)
            if not plan:
                break
            task,prompt=plan
            for n in task["sources"]:
                subset.pop(n,None)
            launch(task,prompt)
            if not task["sources"]:
                maintenance=True
    return matrix


def answers(job):
    # The run and slot are reserved by the trusted planner. No archive paths
    # or commands are taken from the submission. Each download is isolated.
    result={}
    for model in job["models"]:
        with tempfile.TemporaryDirectory() as tmp:
            subprocess.run(["gh","run","download",job["run"],"--repo","AnarchoSystems/Collatz",
                            "--name",f"answer-{job['slot']}-{model}","--dir",tmp],
                           check=True,timeout=45,stdout=subprocess.DEVNULL)
            path=Path(tmp)/"answer.json"
            gate.require(not path.is_symlink() and path.stat().st_size<=100000)
            result[model]=json.loads(path.read_text())
    return result


def collect(store,s,repo,version,now):
    # Old synchronous reservations are abandoned on policy migration.
    s.pop("wave",None)
    workers=s.setdefault("workers",[])
    limits(s,now,len(workers))
    runs={}
    with ThreadPoolExecutor(max_workers=8) as pool:
        ready=[]
        for j in list(workers):
            t=j["task"]
            run=j["run"]
            if t["policy"]!=version:
                workers.remove(j)
                continue
            if run not in runs:
                meta=store.call("GET",f"actions/runs/{run}")
                if meta["path"]!=".github/workflows/collaboration.yml" or meta["run_attempt"]!=1:
                    runs[run]=(True,set())
                    ready.append((j,None))
                    continue
                artifacts=store.call("GET",f"actions/runs/{run}/artifacts?per_page=100")["artifacts"]
                runs[run]=(meta["status"]=="completed",{a["name"] for a in artifacts if not a["expired"] and a["size_in_bytes"]<=150000})
            done,names=runs[run]
            if all(f"answer-{j['slot']}-{m}" in names for m in j["models"]):
                ready.append((j,pool.submit(answers,j)))
            elif (done and now-j["started"]>90) or now-j["started"]>2100:
                ready.append((j,None))
        for j,future in sorted(ready,key=lambda pair:pair[0]["task"]["role"]=="publish"):
            t=j["task"]
            name=lane(t["role"])
            if future:
                try:
                    outputs=future.result()
                except (OSError,subprocess.SubprocessError,ValueError):
                    if now-j["started"]<2100:
                        continue
                    outputs=None
            else:
                outputs=None
            workers.remove(j)
            s["job"]=j
            s["draft"]=j.get("candidate")
            try:
                if outputs is None:
                    feedback(s,name,now,False)
                    raise ValueError("missing panel")
                if name=="publication" and t["base"]!=store.ref(MAIN):
                    # Return the candidate for deterministic rebuilding and fresh screening.
                    s["proposals"].append(s["draft"])
                    s.update(job=None,draft=None)
                    continue
                finish(store,s,repo,outputs,now)
                feedback(s,name,now,True)
            except (ValueError,TypeError,KeyError,AttributeError) as err:
                if s["intent"]:
                    raise
                print("Deferred",j["run"],j["slot"],type(err).__name__)
                for src in t["sources"].values():
                    s["items"][src["key"]]["delayed"]=True
            if s["draft"]:
                s.setdefault("proposals",[]).append(s["draft"])
            s.update(job=None,draft=None)
        store.save(s)


def run():
    now,version,main = int(time.time()),gate.version(),os.environ["GITHUB_SHA"]
    run_id = os.environ["GITHUB_RUN_ID"]
    store = Store(GitHub())
    if store.ref(MAIN)!=main:
        print("Superseded workflow revision")
        return
    state = store.load(main,now)
    repo = ".git"

    recover(store,state,now)
    if state["job"]:
        for src in state["job"]["task"]["sources"].values():
            state["items"][src["key"]]["delayed"]=True
    state["job"]=None
    if state["draft"] and not state["intent"]:
        state.setdefault("proposals",[]).insert(0,state["draft"])
        state["draft"]=None
    collect(store,state,repo,version,now)
    tip=store.ref(MAIN)
    if tip!=main:
        store.save(state)
        contributors.notify(store,state)
        store.call("POST","actions/workflows/collaboration.yml/dispatches",dict(ref=MAIN,inputs=dict(task="tick")))
        return
    action = os.environ.get("TASK","")
    full = now>=state["reconcile"] or action=="reconcile"
    try:
        verification(store,state,main,now,full)
        state.pop("verification_retry",None)
    except (APIError,urllib.error.URLError,TimeoutError,ValueError) as exc:
        # A verification service outage cannot authorize a certificate or stop intake.
        state["verification_retry"]=dict(sha=main,at=now,error=type(exc).__name__)
    count_history(state,repo,main)
    prs = discover(store,state,version,now,full)
    if action=="initialize":
        return
    if action=="daily":
        state.update(daily=0,maintenance_after=0)
    if action=="retry":
        n = int(os.environ["NUMBER"])
        item = state["items"][identity(store.pr(n),version)]
        if item["status"]=="held":
            item.update(status="new",after=0)
    matrix=plan_wave(state,repo,main,version,now,prs,run_id,action,Path(os.environ["RUNNER_TEMP"]))
    if matrix:
        with open(os.environ["GITHUB_OUTPUT"],"a") as f:
            print("models="+gate.dump([dict(slot=j["slot"],sha=j["prompt"],models=gate.dump(j["models"])) for j in state["workers"] if j["run"]==run_id]),file=f)
            for i in {v["slot"] for v in matrix}:
                print(f"slot{i}=yes",file=f)
    store.save(state)
    contributors.notify(store,state)


if __name__=="__main__":
    run()
