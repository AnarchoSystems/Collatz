"""Authenticated Git credit and restartable contributor receipts."""
import re
import urllib.error

import admission as gate
from ghapi import APIError, BOT, quote

ROOT = "https://github.com/AnarchoSystems/Collatz"
AUTOMATION = dict(name=BOT, email="41898282+github-actions[bot]@users.noreply.github.com")


def credit(user, raw=None):
    login, uid = user["login"], user["id"]
    gate.require(re.fullmatch(r"[a-zA-Z0-9-]+",login) and type(uid) is int and uid > 0)
    name, email = login, f"{uid}+{login}@users.noreply.github.com"
    if raw:
        if re.fullmatch(r"[\w .’'\-]{1,80}",raw["name"]) and raw["name"].strip():
            name = raw["name"].strip()
        if raw["email"].lower() in (email.lower(),login.lower()+"@users.noreply.github.com"):
            email = raw["email"]
    return dict(name=name,email=email)


def authors(store, source, item):
    # Only use account links GitHub supplies for exact non-merge input commits.
    found = {}
    for sha in source["commits"]:
        row = store.call("GET","commits/"+sha)
        gate.require(row["sha"] == sha)
        user = row.get("author")
        if user and user.get("type") == "User":
            found.setdefault(user["id"],credit(user,row["commit"]["author"]))
    return list(found.values()) or [credit(dict(login=item["author"],id=item["author_id"]))]


def byline(packet, message):
    people = {}
    for n,source in sorted(packet["task"]["sources"].items(),key=lambda p:int(p[0])):
        if any(d["number"]==int(n) and d["outcome"] in ("accepted","partial") for d in packet["decisions"]):
            for person in source["credit"]:
                people.setdefault(person["email"].lower().split("+")[-1],person)
    names = list(people.values())
    if not names:
        return None, message
    if len(names)>1:
        message += "\n\n" + "\n".join(f"Co-authored-by: {p['name']} <{p['email']}>" for p in names[1:])
    return names[0], message


def receipt(item, state):
    status = item["status"]
    title = f"**Research submission · {status}** · `{item['head'][:12]}`"
    lines = [title]
    pkg=item.get("package")
    if pkg:
        rows=pkg.get("plan",[]) if pkg.get("clearance") else []
        lines.append(f"Evidence units screened {len(pkg['votes'])}/{len(pkg['units'])}. Whole-package review required.")
        if rows:
            lines.append(f"Results processed {len(pkg['results'])}/{len(rows)}.")
            for i,row in enumerate(rows):
                lines.append(f"**Result {i+1}**")
                if i>=len(pkg["results"]):
                    lines.extend(["Pending",quote(row["category"]+" · "+row["summary"])])
                else:
                    rec=pkg["results"][i]
                    d=rec["decision"]
                    lines.append(quote(d["category"]))
                    lines.append(receipt(dict(rec,status=d["outcome"],head=item["head"]),state).split("No reply or branch update")[0])
        if status=="held":
            lines.append("Processing held for maintainer inspection.")
        if status=="malicious":
            lines.append("Rejected by security screening.")
        if sum(map(len,lines))>55000:
            lines=[title,f"Completed {len(pkg['results'])}/{len(rows)} results.",
                   f"[Full dispositions and commits]({ROOT}/blob/collaboration-ledger/queue.json)"]
        return "\n\n".join(lines+["No reply or branch update is required."])
    if status == "held":
        lines.append("Processing is on hold for a safety or eligibility check. The maintainers will investigate.")
    elif status == "malicious":
        lines.append("Rejected by security screening. The submitted material cannot be published.")
    elif status in ("new","ready"):
        lines.append("Processing is delayed. The desk will retry automatically.")
    else:
        d = item["decision"]
        lines.append(quote(d["summary"]))
        if d.get("omitted"):
            lines.extend(["Omitted and why",quote(d["omitted"])])
        accepted = status in ("accepted","partial")
        sha = item.get("commit") if accepted else item.get("base","main")
        if accepted:
            lines.append(f"[Integration {sha[:12]}]({ROOT}/commit/{sha})")
        elif status=="duplicate":
            lines.append("Already covered here")
        else:
            lines.append("No integration was published for this submission.")
        for path in d["paths"]:
            gate.require(gate.path_ok(path))
            lines.append(f"[`{path}`]({ROOT}/blob/{sha}/{path})")
        if accepted:
            passed = state["verify"].get(sha,{}).get("passed")
            if d.get("claims"):
                label = "Preservation pending. The formal results are unverified."
                if passed:
                    label = f"[Mechanical preservation passed]({ROOT}/actions/runs/{passed['verify']}) for the mapped Lean results."
                elif (state.get("repair") or {}).get("sha")==sha:
                    label = "Verification failed. The formal results remain unverified pending repair."
                lines.append(label)
            label={"formal-pending":"formalized Lean","partial-formal":"partial formalization"}.get(d["status"],d["status"])
            lines.append(f"Classification · {label}."
                         " Paper arguments and unfinished claims have no mechanical certificate.")
    return "\n\n".join(lines+["No reply or branch update is required."])


def notify(store,state):
    # The ledger is the outbox. Recover even if GitHub accepted POST but we lost its response.
    for key,item in state["items"].items():
        status=item["status"]
        if status=="superseded" or (status in ("new","ready") and not item.get("fetch_error")
                                   and not item.get("delayed") and not item.get("package")):
            continue
        marker=f"<!-- research-receipt-{key} -->"
        body=receipt(item,state)+"\n\n"+marker
        if item.get("notified")==gate.digest(body):
            continue
        try:
            path=f"issues/{item['number']}/comments"
            page=1
            while True:
                batch=store.call("GET",path+f"?per_page=100&page={page}")
                old=next((c for c in batch if c["user"]["login"]==BOT and
                          (c["body"] or "").endswith(marker)),None)
                if old or len(batch)<100:
                    break
                page+=1
            if not old:
                old=store.call("POST",path,dict(body=body))
            elif old["body"]!=body:
                old=store.call("PATCH",f"issues/comments/{int(old['id'])}",dict(body=body))
            item.update(notified=gate.digest(body),comment=old["id"])
            item.pop("notification_retry",None)
        except (APIError,urllib.error.URLError,TimeoutError) as err:
            item["notification_retry"]=type(err).__name__
    store.save(state)
