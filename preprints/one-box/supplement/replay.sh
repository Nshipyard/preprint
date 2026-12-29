#!/bin/sh
set -eu
src=$(CDPATH= cd "$(dirname "$0")" && pwd)
base=$src/../verification
if grep -Enw 'sorry|admit|sorryAx|axiom' "$src"/*.lean "$base"/*.lean "$src"/../lean/*.lean; then
    exit 1
fi
echo "Source placeholder scan passed."
log=$(mktemp)
trap 'rm -f "$log"' EXIT
sh "$base/replay.sh" "$1" > "$log" || { cat "$log"; exit 1; }
cat "$log"
tmp=$(sed -n 's/^Building in //p' "$log")
cd "$1"
unset LEAN_PATH LEAN_SRC_PATH LEAN_SYSROOT ELAN_TOOLCHAIN
prefix=$(lake env lean --print-prefix)
paths=$(lake env printenv LEAN_PATH)
cp "$src"/Tick.lean "$src"/Count.lean "$tmp/"
cd "$tmp"
export LEAN_PATH="$tmp:$paths"
for f in Tick Count; do
    "$prefix/bin/lean" -DwarningAsError=true -o "$f.olean" "$f.lean" > "$f.log" 2>&1 || { cat "$f.log"; exit 1; }
done
cat Tick.log Count.log > supplement.log
cat supplement.log
test "$(wc -l < supplement.log)" -eq 9
test "$(grep -Fc 'depends on axioms: [propext, Classical.choice, Quot.sound]' supplement.log)" -eq 9
echo "All nine supplement reports passed."
