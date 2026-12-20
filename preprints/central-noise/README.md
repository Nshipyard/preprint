# Independent link noise preserves a critical SU(2) correlation

**Research Director: Richardson Dackam**

Nshipyard · Preprint v1 · 20 December 2026 · Independent review pending

[PDF](paper.pdf) · [Source](paper.typ) · [Citation](CITATION.cff) · [Scope and prior work](PRIOR_ART.md) · [Interactive model](https://www.nshipyard.com/research#central-noise)

## Verification scope

Lean checks the channel, edge moments and covariance reduction given the single-block mean, and propagates a supplied spin bound. The gauge law, Haar inputs, Ising limit and reflection argument remain informal.

[Noise](Noise.lean) checks scalar moment arithmetic. [Channel](Channel.lean) proves positivity and the conditional moment and independent product formulas. [Persistence](Persistence.lean) checks sign pairing and the transfer of a supplied lower envelope through the covariance identities. The demo sets the mean multiplier per link directly. It does not infer the multiplier from a measured noise strength.

Run `python3 checks.py` with SciPy (tested with 1.18.1) for the [finite spin and quadrature controls](checks.txt). Compare within floating-point rounding.

## Reproduction

Run `typst compile paper.typ` with Typst 0.15.2 and Libertinus Serif. For Lean use a built Lake workspace with Lean 4.32.0 and Mathlib commit 81a5d257c8e410db227a6665ed08f64fea08e997 under .lake/packages/mathlib. From this directory run

```sh
LEAN_PROJECT=/absolute/path/to/workspace sh check.sh
```

The script compiles the files in a temporary output directory with warnings as errors and compares the printed dependencies with [the axiom reports](axioms.txt).

OpenAI Codex assisted with mathematical reasoning, adversarial checks, drafting and formalization. Originality remains unresolved. Manuscript and notes under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Original code under [MIT](../../LICENSE-MIT).
