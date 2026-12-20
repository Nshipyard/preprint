#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
source env.sh
test "$(git -C "$base/.lake/packages/mathlib" rev-parse HEAD)" = 81a5d257c8e410db227a6665ed08f64fea08e997
lean --version | grep '4.32.0'
files=(Haar Score Bound Assembly Geometry Certificate Quaternion Build Lattice Free Interacting Window Torus Spin Frame Family Contraction Drift Views Inner Floor Outer Combine Seams Matching Slabs Incidence AllCoupling ComplexCase Checks Mean)
for m in "${files[@]}"; do
  bash run "$m"
  echo "Compiled $m"
done
python3 -B audit.py "${files[@]}"
lean -j2 -DwarningAsError=true Statements.lean > ../logs/statements.log
echo "Printed the definitions and statements"
