#!/usr/bin/env bash
# Install the pinned Lean toolchain from its release tarball, checked against
# a pinned SHA-256 (no elan, no "latest" script). Prints the bin directory.
# Usage: install-lean.sh DEST
set -euo pipefail
VERSION=4.36.0
SHA256=2b7ab1ed8b92d2e6abfaf41344823b510064dbc9c0260cac73eb496ab2dea6eb
DEST=$1
mkdir -p "$DEST"
tarball="$DEST/lean.tar.zst"
curl -sSfL --retry 3 -o "$tarball" \
  "https://github.com/leanprover/lean4/releases/download/v$VERSION/lean-$VERSION-linux.tar.zst"
echo "$SHA256  $tarball" | sha256sum -c --quiet -
tar --zstd -xf "$tarball" -C "$DEST"
rm "$tarball"
echo "$DEST/lean-$VERSION-linux/bin"
