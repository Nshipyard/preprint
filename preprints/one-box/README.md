# A one-box criterion for spectral gaps on periodic lattices

[Zenodo v1.2 · DOI 10.5281/zenodo.25764800](https://doi.org/10.5281/zenodo.25764800) · [Citation](CITATION.cff) · [Pre-deposit audit](AUDIT.md)

[Preprint v1](paper.pdf) · [Source](paper.tex) · [Review and changes](REVIEW.md) · [Publication policy](../../PUBLICATION_POLICY.md)

For a symmetric periodic partition function with positive trace-class transfer operators, small excited weight on one box implies a spectral gap uniform along spatial doublings. In four dimensions the sufficient threshold is 0.0099. The result is conditional. No uniform starting estimate for continuum Yang–Mills is known from this work.

## Supplement 1.2 · Counting states on one Wilson box

[Supplement 1.2](supplement/supplement.pdf) · [Proof scope and replay](supplement/)

The two-period identity expresses a sufficient one-box count as an integral of Wilson plaquette differences. The supplement also proves a local charge bound, a reflected tick identity and a weak-coupling limit on one open SU(2) square. The uniform count and physical mass gap remain open. Independent review is pending.

## Verification supplement 1.1

[Lean sources, theorem scope and replay](verification/README.md) · [Axiom report](verification/axioms.log)

Lean now checks the four-dimensional transfer from summable spectra and axis symmetry under the one-box hypothesis. It also checks a symmetric positive Wilson transfer map on continuous real functions. Identifying its Hilbert-space trace powers with the periodic partition functions remains outside Lean.

## Reproduction

Run these commands in this directory. Python 3.9 or newer needs only the standard library. Tectonic 0.17.0 builds the manuscript from the local source and style.

    python3 -I check.py
    tectonic paper.tex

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

These eight earlier declarations alone do not establish the Wilson construction, the trace-class argument, the full theorem, the revised rational comparison or the starting condition. See the supplement above for the additional checks. AI assisted with the research, drafting, formalization and checks. Independent human review and priority assessment remain pending.

Manuscript and notes © 2026 Nshipyard under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Original code under [MIT](../../LICENSE-MIT). Third-party tools retain their own licenses.
