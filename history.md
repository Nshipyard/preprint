# Preprint history

## December 29, 2026

### 29 December 2026 · One-box v1.3

[A Lean Formalization and Alternative Proof of a One-Box Spectral Gap Criterion for Periodic Lattices](preprints/one-box/paper.pdf)

[Supplement 1.3](preprints/one-box/supplement/supplement.pdf) · [Prior work](preprints/one-box/PRIOR.md) · [Lean and reproduction](preprints/one-box/) · [Zenodo DOI 10.5281/zenodo.25766825](https://doi.org/10.5281/zenodo.25766825)

This revision gives an alternative proof of an existing criterion, credits earlier mathematical and Lean work, and documents a fresh replay. Lean checks the conditional four-dimensional spectral argument and a separate Wilson map. The uniform starting estimate and continuum Yang–Mills mass gap remain open.

#### Earlier releases

### 29 December 2026 · Counting states on one Wilson box

[Supplement 1.2](https://github.com/Nshipyard/preprint/blob/1ed5f3d/preprints/one-box/supplement/supplement.pdf) · [Proof scope and replay](https://github.com/Nshipyard/preprint/tree/1ed5f3d/preprints/one-box/supplement/) · [Zenodo v1.2 · DOI 10.5281/zenodo.25764800](https://doi.org/10.5281/zenodo.25764800)

The two-period identity expresses a sufficient one-box count as an integral of Wilson plaquette differences. The supplement also proves a local charge bound, a reflected tick identity and a weak-coupling limit on one open SU(2) square. The uniform count and physical mass gap remain open. Independent review is pending.

### One-box verification supplement 1.1 · Prepared 28 December, released 29 December 2026

[Lean verification and limits](https://github.com/Nshipyard/preprint/tree/1ed5f3d/preprints/one-box/verification/README.md) · [Unchanged manuscript v1](https://github.com/Nshipyard/preprint/blob/1ed5f3d/preprints/one-box/paper.pdf)

Lean checks the conditional four-dimensional spectral transfer and a separate Wilson transfer map on continuous real functions. The operator-to-trace identification and the continuum starting estimate remain outside the verification. Independent review is pending.

## December 28, 2026

### 28 December 2026 · One-box transfer v1

[A one-box criterion for spectral gaps on periodic lattices](https://github.com/Nshipyard/preprint/blob/1ed5f3d/preprints/one-box/paper.pdf) · [Reproduction and Lean scope](https://github.com/Nshipyard/preprint/tree/1ed5f3d/preprints/one-box/README.md) · [Review and changes](https://github.com/Nshipyard/preprint/tree/1ed5f3d/preprints/one-box/REVIEW.md)

Small excited weight on one periodic box implies a uniform transfer-matrix gap along spatial doublings. The four-dimensional starting bound remains open for continuum Yang–Mills. Independent review is pending. Manuscript and notes use [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Original code uses [MIT](LICENSE-MIT).

This revision replaces a numerical monotonicity check with exact bounds and limits the conclusion to the finite-volume theorem. See the [earlier public draft](https://github.com/richardsondx/yang-mills-one-box/tree/d70435bc03cbb1596233671c12d33f007a018700).

## December 20, 2026

### 20 December 2026 · Lattice observations and noise v1

- [A nine-position contrast test from short SU(2) loop traces](preprints/nine-positions/paper.pdf) · [Lean and scope](preprints/nine-positions/README.md) · [Prior work](preprints/nine-positions/PRIOR_ART.md)
- [Independent link noise preserves a critical SU(2) correlation](preprints/central-noise/paper.pdf) · [Lean and scope](preprints/central-noise/README.md) · [Prior work](preprints/central-noise/PRIOR_ART.md)

Both preprints include partial Lean proofs. Independent review is pending. Manuscripts and notes use [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Original code uses [MIT](LICENSE-MIT).

### 20 December 2026 · Wilson lattice preprints v1

- [A uniform lower bound for two-slice plaquette variance in SU(2) lattice gauge theory](preprints/wilson-variance/paper.pdf) · [Proofs and scope](preprints/wilson-variance/README.md)
- [A variance floor and a canonical source scale for the spatial Wilson action](preprints/wilson-response/paper.pdf) · [Proofs and scope](preprints/wilson-response/README.md)

Lean verifies the main finite-lattice variance bound and selected companion results. Independent review and priority assessment remain open. Neither paper establishes a physical mass gap. Manuscripts and notes use [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Original code uses [MIT](LICENSE-MIT).


Released three version 1 preprints with partial Lean formalizations, AI disclosures and prior-work comparisons. Independent review and historical priority remain open.

- [Almost constant modulus in a soft spectral band](preprints/band-footprint/paper.pdf) · [Lean](preprints/band-footprint/Footprint.lean) · [Scope and prior work](preprints/band-footprint/PRIOR_ART.md)
- [Orientation grouping in a stationary patch comparison](preprints/patch-comparison/paper.pdf) · [Lean](preprints/patch-comparison/Patch.lean) · [Scope and prior work](preprints/patch-comparison/PRIOR_ART.md)
- [Loss of information on sparse networks of thin Wilson paths](preprints/thin-paths/paper.pdf) · [Lean](preprints/thin-paths/Strip.lean) · [Scope and prior work](preprints/thin-paths/PRIOR_ART.md)

## Repository policy

Added the [preprint disclaimer and publication policy](PUBLICATION_POLICY.md). No manuscript or verification archive changed.

## December 17, 2026

Published [v0.5 on Zenodo](https://doi.org/10.5281/zenodo.25335276) with verification archive revision 2. Added a comparison with Studden (1968) to the repository. The archived manuscript is unchanged.

**v0.5 verification update.** The manuscript is unchanged. Attainment.lean proves existence of the true maximum and strict separation of the supremum outside the sharp region. The clean replay now covers 32 modules and 126 public theorems. Independent review remains pending.

**Sharp Spectral Detection Bounds Under Deterministic Measurement Errors · v0.5** revises [v0.4](https://github.com/Nshipyard/preprint/commit/e3456372dce24674938a895496613bc27701e9f1) to foreground the bounded-error criterion. The original noisy example used 0.01%. Announcement and Witness now cover the 0.1% example in public communications. The other 29 modules are unchanged. Replayed all 31 modules and audited 124 public theorem dependencies. The physical interpretation, independent review and novelty remain open. Private at that stage.
