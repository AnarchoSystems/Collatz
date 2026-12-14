"""Validate verify.yml inputs, or turn a policy result into job outputs.

    verify_inputs.py PR HEAD BASE        exit 1 unless well formed
    verify_inputs.py --outputs FILE      print verdict=... and policy=<compact JSON>
"""
import json
import re
import sys

HEX = re.compile(r"[0-9a-f]{40}")


def main(argv):
    if argv[:1] == ["--outputs"]:
        d = json.load(open(argv[1]))
        print(json.dumps(d, indent=1)[:20000], file=sys.stderr)
        compact = {"verdict": d["verdict"], "patch_id": d.get("patch_id"), "main": d.get("main", False),
                   "reject": [str(x)[:300] for x in d.get("reject", [])[:30]],
                   "escalate": [str(x)[:300] for x in d.get("escalate", [])[:30]],
                   "files": len(d.get("files", []))}
        print(f"verdict={d['verdict']}")
        print("policy=" + json.dumps(compact))
        return 0
    pr, head, base = argv
    if not (pr == "" or (pr.isdigit() and len(pr) < 8)) or not HEX.fullmatch(head) or not HEX.fullmatch(base):
        print("malformed inputs", file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
