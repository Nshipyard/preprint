#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
source env.sh
lean --version | grep '4.32.0'
test "$(git -C "$base/.lake/packages/mathlib" rev-parse HEAD)" = 81a5d257c8e410db227a6665ed08f64fea08e997
files=(Exterior Slicing Positive Excess Crossing Threshold Endpoint)
for f in "${files[@]}";do
  bash run "$f"
  echo "Compiled $f"
done
python3 -B audit.py "${files[@]}"
