# A uniform lower bound for two-slice plaquette variance in SU(2) lattice gauge theory

**Research Director: Richardson Dackam**

Nshipyard · 01C · Preprint v1 · 20 December 2026 · Independent review pending

[PDF](paper.pdf) · [LaTeX](paper.tex) · [Citation](CITATION.cff) · [Prior work](PRIOR_ART.md) · [Interactive bound](https://www.nshipyard.com/research#wilson-variance)

## Result and scope

Take a weighted sum of spatial plaquette half-traces and subtract the same reading at a distinct time on a periodic four-dimensional lattice. If M is the sum of squared coefficient magnitudes and F is the difference, then

    Var(F) / 2 ≥ 8 M / ((7/2 + 6β)(143/4 + 82β)).

All four periods are at least four. The bound holds for every β ≥ 0 and arbitrary complex weights. The interactive graph sets M = 1 and rounds the displayed lower bound down. The result leaves the physical mass gap open.

[Mean.lean](proofs/closure/lean/Mean.lean) proves Slice.Lattice.varianceWilson. The formal model uses unit quaternions and normalized configuration Haar measure. The conventional identification with the SU(2) matrix group is outside the formal proof. Read the [statements](proofs/closure/logs/statements.log) and [183 axiom reports](proofs/closure/logs/axioms.log). No continuum limit is constructed.

## Checks and limitations

An AI-assisted adversarial check exposed an earlier ordering error. Enumerating the four incident links did not trace a closed perimeter. The corrected action and observable use the ordered loop with the last two links inverted. A pure-gauge regression passed all 256 cases for the corrected loop and failed 128 for the earlier word. See the counterexample in the paper and the gauge invariance theorem in [Checks](proofs/closure/lean/Checks.lean). The unordered examples in the sources are controls only.

## Reproduce

Clone this repository. Use Lean 4.32.0, Python 3 and a built Lake workspace with Mathlib at commit 81a5d257c8e410db227a6665ed08f64fea08e997 under .lake/packages/mathlib. The runner reads compiled dependencies from the workspace. From this directory run

```sh
export YM_LEAN_BASE=/absolute/path/to/your/lake-workspace
bash proofs/closure/lean/check.sh
tectonic paper.tex
```

The runner rebuilds 31 local modules with warnings as errors and checks theorem dependencies against propext, Classical.choice and Quot.sound. The other proof directories support the [companion paper](../wilson-response/).

AI assisted with derivation, formalization, adversarial checks and drafting. Historical priority is unresolved. Manuscript and notes under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Original code under [MIT](../../LICENSE-MIT).
