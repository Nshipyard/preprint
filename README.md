# Nshipyard Preprints

**Research Director: Richardson Dackam**

**These are research preprints.** They may contain errors and may appear before independent review. Check each version’s review status and the precise scope of any machine-checked proofs.

[Publication policy](PUBLICATION_POLICY.md) · [Release history and corrections](history.md)

## Released preprints

### 29 December 2026 · Counting states on one Wilson box

[Supplement 1.2](preprints/one-box/supplement/supplement.pdf) · [Proof scope and replay](preprints/one-box/supplement/) · [Zenodo v1.2 · DOI 10.5281/zenodo.25764800](https://doi.org/10.5281/zenodo.25764800)

The two-period identity expresses a sufficient one-box count as an integral of Wilson plaquette differences. The supplement also proves a local charge bound, a reflected tick identity and a weak-coupling limit on one open SU(2) square. The uniform count and physical mass gap remain open. Independent review is pending.

### One-box verification supplement 1.1 · Prepared 28 December, released 29 December 2026

[Lean verification and limits](preprints/one-box/verification/README.md) · [Unchanged manuscript v1](preprints/one-box/paper.pdf)

Lean checks the conditional four-dimensional spectral transfer and a separate Wilson transfer map on continuous real functions. The operator-to-trace identification and the continuum starting estimate remain outside the verification. Independent review is pending.

### 28 December 2026 · One-box transfer v1

[A one-box criterion for spectral gaps on periodic lattices](preprints/one-box/paper.pdf) · [Reproduction and Lean scope](preprints/one-box/README.md) · [Review and changes](preprints/one-box/REVIEW.md)

Small excited weight on one periodic box implies a uniform transfer-matrix gap along spatial doublings. The four-dimensional starting bound remains open for continuum Yang–Mills. Independent review is pending. Manuscript and notes use [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Original code uses [MIT](LICENSE-MIT).

### 20 December 2026 · Lattice observations and noise v1

- [A nine-position contrast test from short SU(2) loop traces](preprints/nine-positions/paper.pdf) · [Lean and scope](preprints/nine-positions/README.md) · [Prior work](preprints/nine-positions/PRIOR_ART.md)
- [Independent link noise preserves a critical SU(2) correlation](preprints/central-noise/paper.pdf) · [Lean and scope](preprints/central-noise/README.md) · [Prior work](preprints/central-noise/PRIOR_ART.md)

Both preprints include partial Lean proofs. Independent review is pending. Manuscripts and notes use [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Original code uses [MIT](LICENSE-MIT).

### 20 December 2026 · Wilson lattice preprints v1

- [A uniform lower bound for two-slice plaquette variance in SU(2) lattice gauge theory](preprints/wilson-variance/paper.pdf) · [Proofs and scope](preprints/wilson-variance/README.md)
- [A variance floor and a canonical source scale for the spatial Wilson action](preprints/wilson-response/paper.pdf) · [Proofs and scope](preprints/wilson-response/README.md)

Lean verifies the main finite-lattice variance bound and selected companion results. Independent review and priority assessment remain open. Neither paper establishes a physical mass gap. Manuscripts and notes use [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Original code uses [MIT](LICENSE-MIT).


### 20 December 2026 · Version 1

- [Almost constant modulus in a soft spectral band](preprints/band-footprint/paper.pdf) · [Lean](preprints/band-footprint/Footprint.lean) · [Scope and prior work](preprints/band-footprint/PRIOR_ART.md)
- [Orientation grouping in a stationary patch comparison](preprints/patch-comparison/paper.pdf) · [Lean](preprints/patch-comparison/Patch.lean) · [Scope and prior work](preprints/patch-comparison/PRIOR_ART.md)
- [Loss of information on sparse networks of thin Wilson paths](preprints/thin-paths/paper.pdf) · [Lean](preprints/thin-paths/Strip.lean) · [Scope and prior work](preprints/thin-paths/PRIOR_ART.md)

Lean checks selected scalar steps. Independent review is pending. Each manuscript and its notes use [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/), and the original Lean files use [MIT](LICENSE-MIT).

### 17 December 2026

[Sharp Spectral Detection Bounds Under Deterministic Measurement Errors](preprints/spectral-detection/paper.pdf) · v0.5

Published 17 December 2026 · [DOI 10.5281/zenodo.25335276](https://doi.org/10.5281/zenodo.25335276)

Three perfect readings can miss a slow component worth 7.41% of the initial signal in our model. We derive an explicit inequality that determines when the detection bound remains attainable under deterministic measurement errors.

[Lean proofs](preprints/spectral-detection/lean) · [Proof index](preprints/spectral-detection/README.md) · [Prior art and scope](preprints/spectral-detection/PRIOR_ART.md)

Independent review and the prior-art assessment are pending. [Lean replay instructions](verification/README.md)

## Licenses for spectral detection v0.5

The manuscript (`paper.pdf` and `paper.typ`) is licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Credit Nshipyard, cite the title and version, link the license and indicate any changes.

Original Lean proofs and Python verification scripts are covered by the [MIT License](LICENSE-MIT). Third-party dependencies retain their own licenses. These grants do not cover other materials such as video.
