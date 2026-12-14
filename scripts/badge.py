"""Render a flat status badge as SVG. Statuses are computed by the badge workflow."""
import argparse
import html
import re
from pathlib import Path

COLORS = {"green": "#4c1", "red": "#e05d44", "orange": "#fe7d37", "grey": "#9f9f9f"}


def width(text):
    # Verdana 11px, close enough for short ASCII labels.
    return 7 * len(text) + 10


def render(label, message, color, sha):
    if not re.fullmatch(r"[0-9a-f]{40}", sha):
        raise ValueError("Expected full checked commit SHA")
    fill = COLORS[color]
    lw, mw = width(label), width(message)
    total = lw + mw
    label_e, message_e = html.escape(label), html.escape(message)
    return f'''<svg xmlns="http://www.w3.org/2000/svg" width="{total}" height="20" role="img" aria-label="{label_e}: {message_e}">
  <title>{label_e}: {message_e}; checked commit {sha}</title>
  <rect width="{total}" height="20" rx="3" fill="#555"/>
  <path d="M{lw} 0h{mw - 3}q3 0 3 3v14q0 3-3 3h-{mw - 3}z" fill="{fill}"/>
  <g fill="#fff" font-family="Verdana,DejaVu Sans,sans-serif" font-size="11" text-anchor="middle">
    <text x="{lw / 2}" y="14">{label_e}</text>
    <text x="{lw + mw / 2}" y="14">{message_e}</text>
  </g>
</svg>
'''


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("label")
    p.add_argument("message")
    p.add_argument("color", choices=sorted(COLORS))
    p.add_argument("sha")
    p.add_argument("output", type=Path)
    a = p.parse_args()
    a.output.write_text(render(a.label, a.message, a.color, a.sha), encoding="utf-8")
