# A nine-position contrast test from short SU(2) loop traces

**Research Director: Richardson Dackam**

Nshipyard · Preprint v1 · 20 December 2026 · Independent review pending

[PDF](paper.pdf) · [Source](paper.typ) · [Citation](CITATION.cff) · [Scope and prior work](PRIOR_ART.md) · [Interactive model](https://www.nshipyard.com/research#nine-positions)

## Verification scope

Lean proves the frame identities and the contrast bound given the density identities and rank-eight factorization. Generic orbit reconstruction, conditional averaging and the scaling limit remain informal.

[Frames](Frames.lean) reconstructs orthogonal frame changes from the Gram and mixed matrix identities. [Contrast](Contrast.lean) proves Ordinary.observedContrast using [Ordinary](Ordinary.lean). It assumes a rank-eight factorization, the single and coherent pair formulas, normalized densities, and a left inverse with bounded absolute row sums. [Overlap](Overlap.lean) checks auxiliary sign identities. The theorem does not derive its hypotheses from the gauge measure.

The demo uses two equally likely observations. The first eight rows are an orthonormal basis in both outcomes. The ninth is a signed copy of the first row in one observation and its negative in the other. Compare coherent superposition with a random mixture.

## Reproduction

Run `typst compile paper.typ` with Typst 0.15.2 and Libertinus Serif. For Lean use a built Lake workspace with Lean 4.32.0 and Mathlib commit 81a5d257c8e410db227a6665ed08f64fea08e997 under .lake/packages/mathlib. From this directory run

```sh
LEAN_PROJECT=/absolute/path/to/workspace sh check.sh
```

The script compiles the files in a temporary output directory with warnings as errors and compares the printed dependencies with [the axiom reports](axioms.txt).

OpenAI Codex assisted with mathematical reasoning, adversarial checks, drafting and formalization. Originality remains unresolved. Manuscript and notes under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Original code under [MIT](../../LICENSE-MIT).
