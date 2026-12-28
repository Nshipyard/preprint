#!/bin/sh
# Run from any directory. Pass a built Mathlib checkout.
set -eu
src=$(CDPATH= cd "$(dirname "$0")" && pwd)
cd "$1"
unset LEAN_PATH LEAN_SRC_PATH LEAN_SYSROOT ELAN_TOOLCHAIN
test "$(git rev-parse HEAD)" = fc4f59e577feb1a4956671bc04ac18aaaf8cd842
test -z "$(git status --porcelain --untracked-files=no)"
python3 -I - <<'PY'
import json, subprocess
for p in json.load(open("lake-manifest.json"))["packages"]:
    cmd = ["git", "-C", ".lake/packages/" + p["name"]]
    if subprocess.check_output(cmd + ["rev-parse", "HEAD"], text=True).strip() != p["rev"]:
        raise SystemExit("Wrong dependency revision for " + p["name"])
    if subprocess.check_output(cmd + ["status", "--porcelain", "--untracked-files=no"]):
        raise SystemExit("Modified dependency " + p["name"])
PY
tmp=$(mktemp -d)
echo "Building in $tmp"
cp "$src"/*.lean "$tmp/"
prefix=$(lake env lean --print-prefix)
paths=$(lake env printenv LEAN_PATH)
cd "$tmp"
export LEAN_PATH="$tmp:$paths"
"$prefix/bin/lean" --version | grep -F 'Lean (version 4.36.0,'
for f in SectionTwo Spectrum Four Partition WBase WilsonForm Gauge Links Operator Adj Haar Character Transfer Linear Audit
do
    echo "Checking $f"
    if ! "$prefix/bin/lean" -DwarningAsError=true -o "$f.olean" "$f.lean" > "$f.log" 2>&1
    then
        cat "$f.log" >&2
        exit 1
    fi
done
diff -u "$src/axioms.log" Audit.log
test "$(wc -l < Audit.log)" -eq 56
echo "All 56 axiom reports match."
