# Verification supplement 1.1 to the one-box preprint

[Zenodo v1.3 · DOI 10.5281/zenodo.25766825](https://doi.org/10.5281/zenodo.25766825) · [Citation](../CITATION.cff) · [v1.2 AI review](../AUDIT.md)

[Manuscript v1.3](../paper.pdf) · [Axiom report](axioms.log) · [Theorem inventory](Audit.lean) · [Earlier scope](../REVIEW.md)

The threshold, theorem statement and Lean sources are unchanged in the revised paper. This supplement checks the four-dimensional spectral argument and a separate construction of the Wilson transfer map on continuous real functions. **The operator-to-trace identification is still a paper argument.** The continuum starting bound remains open.

## Spectral theorem in Lean

* [SectionTwo](SectionTwo.lean) checks all six rational width comparisons and the three terminal bounds. The monotonicity proof compares exponentials on the relevant interval. The composed recurrence and gap estimate concern four dimensions.
* [Spectrum](Spectrum.lean) bounds the countably infinite excited sum by summability. A single largest eigenvalue is set aside. Equal eigenvalues among the remaining terms stay in the sum. The comparison uses the full trace for an upper bound and one leading term for a lower bound.
* [Four](Four.lean) instantiates all three time-space swaps at the same parameters, widens the three spatial directions in succession and doubles time. The theorem Boxes.gap assumes the starting bound on U and bounds every positive remaining eigenvalue relative to the top at every spatial doubling.
* [Partition](Partition.lean) normalizes unscaled levels. Theorem gap_from_Z starts with a positive top value and a nonnegative summable list dominated by it at each width, the three permutation identities for the power sums, and the initial condition 2 log Z(w,L) − log Z(w,2L) ≤ 99/10000. It concludes −log(λᵢ/λ₀) ≥ log(20/19)/L for every positive remaining level at spatial width 2·2ᵏL. A zero level requires no logarithm. No uniformity across different lattice actions is assumed or derived.

## Wilson construction in Lean

* [WilsonForm](WilsonForm.lean) proves nonnegativity of the exponential Gram kernel on a compact slice for continuous real tests. Each power has a nonnegative integrated quadratic form. Dominated convergence passes to the exponential. [WBase](WBase.lean) contains imports.
* [Gauge](Gauge.lean), [Links](Links.lean) and [Character](Character.lean) check the vertex action, projection, and temporal plaquette formula. The representation input consists of continuous complex entries satisfying multiplication and inverse-adjoint identities. For the paper take b equal to β divided by the dimension. The character calculation needs b ≥ 0. The feature coordinates use its square root.
* [Operator](Operator.lean), [Adj](Adj.lean), [Haar](Haar.lean) and [Transfer](Transfer.lean) prove continuity, symmetry and nonnegative pairing for the double projection with continuous spatial half weight d. They use finite link and vertex sets, a compact second-countable Hausdorff topological group and Borel probability measures with the stated translation or inversion invariances. Output invariance uses gauge invariance of d and right invariance of the vertex measure. The time-cycle identity pairs spatial half weights pointwise.
* [Linear](Linear.lean) packages the operator as a real linear map on continuous functions. Tmap_apply identifies it with the formula used in the pairing proof.

## Boundary of the verification

These are two separate results. The formalization has no theorem identifying the levels in Partition with eigenvalues of the Wilson map. It does not complete the complex gauge-invariant L² extension, trace-class proof or equality of every trace power with the periodic Wilson integral. The pointwise time-cycle identity alone cannot give that equality. The lattice instantiation, spatial weight and symmetry of the integrated partition function still require their mathematical arguments. The work supplies no estimate establishing the starting bound for the continuum trajectory.

The checks address the risks of removing degenerate states, using finite sums for an infinite spectrum, and inferring operator positivity just from positive kernel entries. Summability, the Gram argument and the explicit spectrum hypotheses address these separately. The earlier [review](../REVIEW.md) and its exclusions still apply. AI assisted with proofs, review and replay. See the [comparison with earlier Lean packages](../COMPARISONS.md). Independent human verification is pending.

## Replay

Use the [pinned Lean and Mathlib setup](../README.md#companion-lean-checks) and Python 3. From this directory pass a built Mathlib checkout with its pinned dependencies to

    sh replay.sh /path/to/mathlib

The [runner](replay.sh) checks the toolchain and Git revisions, compiles the modules in a new temporary directory with warnings treated as errors, and compares the 56 theorem reports with the saved output. They use only subsets of propext, Classical.choice and Quot.sound. The count includes supporting lemmas. It excludes the eight earlier companion declarations. The run trusts the compiler and built dependencies. No external judge or simulation is needed.

Notes under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Original code under [MIT](../../../LICENSE-MIT).
