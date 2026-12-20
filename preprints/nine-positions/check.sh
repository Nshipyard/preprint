#!/bin/sh
set -eu
cd "$(dirname "$0")"
src=$PWD
cd "${LEAN_PROJECT:?Set LEAN_PROJECT to your prepared Lake workspace}"
test "$(git -C .lake/packages/mathlib rev-parse HEAD)" = 81a5d257c8e410db227a6665ed08f64fea08e997
compiler=$(lake env which lean)
"$compiler" --version | grep 'version 4.32.0,'
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
export LEAN_PATH="$out:$(lake env printenv LEAN_PATH)"
cd "$src"
for f in Ordinary Overlap Contrast Frames
do
  "$compiler" -j2 -DwarningAsError=true -o "$out/$f.olean" "$f.lean" >> "$out/report" || { cat "$out/report"; exit 1; }
done
diff -u axioms.txt "$out/report"
cat "$out/report"
