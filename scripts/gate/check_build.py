"""Trusted job: judge the untrusted build artifact. Runs no contributor code.

    python3 -I check_build.py DIR --reference reference.json --nanoda BIN --conron BIN

DIR holds what build_export.sh wrote (adversarial data). Prints JSON with a
"summary" whose values come from fixed enumerations, for the report job.
"""
import argparse
import gzip
import json
import os
import shutil
import sys
import tempfile

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import comparator  # noqa: E402
import preservation

MAX_EXPORT = 6 << 30      # decompressed bytes
MAX_DECLS_FILE = 8 << 20


def judge(d, reference, nanoda, conron, required):
    summary = {"build": "fail", "statement": "broken", "proof": "unverified", "axioms": "nonstandard",
               "conjecture_changed": True, "kernel": "fail", "ok": False}
    out = {"summary": summary, "errors": []}
    try:
        status = json.load(open(os.path.join(d, "status.json")))
        assert status.get("build") in ("ok", "fail") and status.get("proof_target") in ("built", "absent")
    except Exception as e:  # noqa: BLE001 - any malformed artifact fails closed
        out["errors"].append(f"status.json unusable: {type(e).__name__}")
        return out
    if status["build"] != "ok":
        out["errors"].append("the candidate does not build or could not be exported")
        return out
    summary["build"] = "ok"
    try:
        if os.path.getsize(os.path.join(d, "decls.txt")) > MAX_DECLS_FILE:
            raise ValueError("decls.txt too large")
        expect = [l.strip() for l in open(os.path.join(d, "decls.txt"), encoding="utf-8") if l.strip()]
    except Exception as e:  # noqa: BLE001
        out["errors"].append(f"decls.txt unusable: {type(e).__name__}")
        return out
    if not isinstance(required, list) or not all(isinstance(s, str) and s for s in required):
        raise ValueError("invalid independent inventory")
    expect.extend(required)
    if status["proof_target"] == "built":
        expect.append(comparator.TARGET)
    with tempfile.TemporaryDirectory() as tmp:
        path = os.path.join(tmp, "export.ndjson")
        try:
            with gzip.open(os.path.join(d, "export.ndjson.gz"), "rb") as f, open(path, "wb") as g:
                n = 0
                while True:
                    chunk = f.read(1 << 20)
                    if not chunk:
                        break
                    n += len(chunk)
                    if n > MAX_EXPORT:
                        raise ValueError("export too large")
                    g.write(chunk)
        except Exception as e:  # noqa: BLE001
            out["errors"].append(f"export unusable: {type(e).__name__}: {str(e)[:200]}")
            return out
        res, current = comparator.evaluate(path, reference, expect, nanoda, conron, kernel_check=True)
    if res["ok"]:
        try:
            summary["preserved"],summary["obligations"]=preservation.verify(current,reference,nanoda)
        except (ValueError,TypeError,KeyError,OSError,EOFError,RecursionError,comparator.ExportError):
            out["errors"].append("original result preservation failed")
    out["comparator"] = {k: v for k, v in res.items() if k != "kernel"}
    out["kernel"] = {k: {"ok": v["ok"], "log": v["log"][-400:]} for k, v in res.get("kernel", {}).items()}
    out["errors"] += res["errors"]
    kernel_ok = bool(out["kernel"]) and all(v["ok"] for v in out["kernel"].values())
    summary.update({
        "statement": res["statement"] if res["statement"] in ("matches", "broken") else "broken",
        "proof": res["proof"] if res["proof"] in ("verified", "unverified") else "unverified",
        "axioms": res["axioms"] if res["axioms"] in ("standard", "sorry", "nonstandard") else "nonstandard",
        "conjecture_changed": bool(res["conjecture_changed"]),
        "kernel": "ok" if kernel_ok else "fail",
    })
    if status["proof_target"] == "built" and summary["proof"] != "verified":
        out["errors"].append("ProofTarget built but verifiedCollatz was not verified")
    summary["ok"] = (not out["errors"] and res["ok"] and kernel_ok and summary["statement"] == "matches"
                     and summary["axioms"] == "standard")
    return out


def main(argv=None):
    p = argparse.ArgumentParser()
    p.add_argument("dir")
    p.add_argument("--reference", required=True)
    p.add_argument("--nanoda", required=True)
    p.add_argument("--conron", required=True)
    a = p.parse_args(argv)
    for b in (a.nanoda, a.conron):
        if not shutil.which(b):
            raise SystemExit(f"missing checker {b}")
    out = judge(a.dir, json.load(open(a.reference)), a.nanoda, a.conron, json.loads(os.environ["EXPECTED"]))
    out["errors"] = [str(e)[:300] for e in out["errors"][:20]]
    print(json.dumps(out, indent=1))
    return 0


if __name__ == "__main__":
    sys.exit(main())
