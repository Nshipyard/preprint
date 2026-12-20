# Almost constant modulus in a soft spectral band

Nshipyard · Version 1 · Research Director Richardson Dackam

[Manuscript](paper.pdf) · [Typst source](paper.typ) · [Citation](CITATION.cff) · [Related work and adversarial checks](PRIOR_ART.md)

Given a family of slow functions with nearly uniform combined squared density and vanishing Gram operator norm, the positive band below each fixed cutoff eventually admits a unit vector whose squared density approaches equilibrium in L¹. Slow relaxation alone is insufficient. The hypotheses have yet to be established for the intended Wilson application.

## Verification

Use Typst 0.15.2 and Libertinus Serif with `typst compile paper.typ`. In a configured Mathlib project, run `lake env lean /absolute/path/to/Footprint.lean`.

[Footprint.lean](Footprint.lean) checks two scalar implications. `Footprint.event` halves the total discrepancy bound using complementary events. `Footprint.transfer` bounds a squared discrepancy given norm and loss inequalities. Both have axiom reports. The main proposition, the analytic estimates giving the inputs and the examples use written proofs. Independent review is pending.

Use Lean 4.32.0 with Mathlib at `81a5d257c8e410db227a6665ed08f64fea08e997`. GPT-6.3 Astra assisted with the proof, formalization and drafting.

## Release

20 December 2026 · [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) for the manuscript and notes · [MIT](../../LICENSE-MIT) for the original Lean source.
