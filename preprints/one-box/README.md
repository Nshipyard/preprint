# A Lean Formalization and Alternative Proof of a One-Box Spectral Gap Criterion for Periodic Lattices

[Zenodo v1.3 · DOI 10.5281/zenodo.25766825](https://doi.org/10.5281/zenodo.25766825) · [Citation](CITATION.cff) · [v1.2 AI review](AUDIT.md)

[Preprint v1.3](paper.pdf) · [Source](paper.tex) · [Review and changes](REVIEW.md) · [Publication policy](../../PUBLICATION_POLICY.md)

**Version 1.3 gives an alternative proof and a Lean 4 implementation of an existing conditional criterion.** Maloney’s earlier purity bound implies a stronger four-dimensional estimate under the same starting condition for L ≥ 2. Daugherty, Ward and Ryan cover all three dimensions for L ≥ 2. Rémondière previously formalized Wilson and abstract one-box criteria. We claim no priority.

[Comparison and constants](PRIOR.md) · [Supplement and Lean precedents](COMPARISONS.md) · [Fresh Lean reports](replay-v1.3.log) · [Previous Zenodo release](https://doi.org/10.5281/zenodo.25764800)

For a symmetric periodic partition function with positive trace-class transfer operators, small excited weight on one box implies a spectral gap uniform along spatial doublings. In four dimensions the sufficient threshold is 0.0099. The result is conditional. No uniform starting estimate for continuum Yang–Mills is known from this work.

## Supplement 1.3 · Counting states on one Wilson box

[Supplement 1.3](supplement/supplement.pdf) · [Proof scope and replay](supplement/)

The two-period identity expresses a sufficient one-box count as an integral of Wilson plaquette differences. We compare the interpolation to Rémondière, the charged bound to Shen, Takada and Eriksson, and the one-square limit to Yates. We also derive a reflected finite-difference identity for a single insertion. The uniform count and physical mass gap remain open. Independent review is pending.

## Verification supplement 1.1

[Lean sources, theorem scope and replay](verification/README.md) · [Axiom report](verification/axioms.log)

Lean now checks the four-dimensional transfer from summable spectra and axis symmetry under the one-box hypothesis. It also checks a symmetric positive Wilson transfer map on continuous real functions. Identifying its Hilbert-space trace powers with the periodic partition functions remains outside Lean.

## Revision and credits

Version 1.3 corrects the attribution in both PDFs and adds reproducible comparisons. The theorem, thresholds and Lean sources are unchanged. The earlier AI reviews concern v1.2. The new checks cover the references, constants, PDF builds and a fresh replay of the Lean files.

Richardson Dackam used GPT-6.3 Astra for most of the one-box research and Meta’s Muse Wonder for discussion. Claude Opus 5.6 gave a second opinion and Gemini 4 Neon reviewed the brainstorming. Both separately reviewed the v1.2 manuscripts and selected proofs via OpenRouter. AI assisted with drafting, formalization and revision. Human peer review is pending.

## Reproduction

Run these commands in this directory. Python 3.9 or newer needs only the standard library. Tectonic 0.17.0 builds the manuscript from the local source and style.

    python3 -I check.py
    python3 -I check_prior.py
    tectonic paper.tex
    (cd supplement && tectonic supplement.tex)

The arithmetic check verifies the six consecutive rational comparisons and three final contraction bounds. No simulation or private dataset enters the theorem.

### Companion Lean checks

The [earlier public draft](https://github.com/richardsondx/yang-mills-one-box/tree/d70435bc03cbb1596233671c12d33f007a018700) supplied the three unmodified files under lean/. Comments referring to ONE-BOX.md describe that draft. These lemmas illustrate parts of the older derivation. The direct proof in Section 2 is self-contained.

Use Lean 4.36.0 and [Mathlib at fc4f59e](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842). With Git and elan installed, use a fresh directory for Mathlib. The cache download is optional if Mathlib is already built.

    here="$PWD"
    work=$(mktemp -d)
    git clone https://github.com/leanprover-community/mathlib4.git "$work/mathlib"
    cd "$work/mathlib"
    git checkout fc4f59e577feb1a4956671bc04ac18aaaf8cd842
    lake exe cache get
    for file in "$here"/lean/*.lean
    do
      lake env lean "$file" || exit 1
    done

Each declaration below reports only propext, Classical.choice and Quot.sound.

| File | What Lean checks | Inputs left to the reader |
|---|---|---|
| [Inputs](lean/Inputs.lean) | casimir constructs a nonnegative decreasing correction and exchange identity | Symmetry, positivity and time monotonicity of the excess, lower bound on normalized vacuum log eigenvalue |
| [OneBox](lean/OneBox.lean) | double bounds a finite sum of squares, growth gives the old width bound, contract iterates a quadratic inequality, gap takes logarithms | Nonnegative finite weights, scalar exchange identities and bounds, smallness and the recurrence, exponential comparison |
| [Sharp](lean/Sharp.lean) | widen proves an older width comparison, excited compares two finite sums, reach proves eventual crossing | Exchange and ordering assumptions, termwise spectral domination, geometric decrease respectively |

These eight earlier declarations alone do not establish the Wilson construction, the trace-class argument, the full theorem, the revised rational comparison or the starting condition. See the supplement above for the additional checks. AI assisted with the research, drafting, formalization and checks. Independent human review is pending.

Manuscript and notes © 2026 Nshipyard under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Original code under [MIT](../../LICENSE-MIT). Third-party tools retain their own licenses.
