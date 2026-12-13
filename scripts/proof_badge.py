"""Render a proof-status badge; status is supplied by the Lean-check workflow."""
import argparse
import re
from pathlib import Path

def render(status, sha):
    if not re.fullmatch(r"[0-9a-f]{40}", sha):
        raise ValueError("Expected full checked commit SHA")
    color, label = {
        "verified": ("#4c1", "verified"),
        "unverified": ("#e05d44", "unverified"),
    }[status]
    return f'''<svg xmlns="http://www.w3.org/2000/svg" width="184" height="20" role="img" aria-label="Collatz proof: {label}">
  <title>Collatz proof: {label}; checked commit {sha}</title>
  <rect width="184" height="20" rx="3" fill="#555"/>
  <path d="M108 0h73q3 0 3 3v14q0 3-3 3h-73z" fill="{color}"/>
  <g fill="#fff" font-family="Verdana,DejaVu Sans,sans-serif" font-size="11" text-anchor="middle">
    <text x="54" y="14">Collatz proof</text>
    <text x="146" y="14">{label}</text>
  </g>
</svg>
'''

if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("status", choices=["verified", "unverified"])
    parser.add_argument("sha")
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    args.output.write_text(render(args.status, args.sha), encoding="utf-8")
