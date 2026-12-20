# Orientation grouping in a stationary patch comparison

Nshipyard · Revision 1 · 20 December 2026

**Research Director: Richardson Dackam**

[PDF](paper.pdf) · [Source](paper.typ) · [Citation](CITATION.cff) · [Prior work and adversarial checks](PRIOR_ART.md) · [Lean](Patch.lean)

Grouping Wilson plaquette conflicts by orientation reduces the limiting sufficient threshold from about 137.18 to 11.43 relative to separate pair charging on the same sine patch. A uniform variance estimate remains necessary to apply this criterion. The generator refreshes links in spacetime. No conclusion about a physical mass gap follows here.

## Replay and limits

Build with Typst 0.15.2 and Libertinus Serif using `typst compile paper.typ`. For the scalar check, from this directory set `patch="$PWD/Patch.lean"`, then run `cd "$LEAN_PROJECT" && lake env lean "$patch"` in a prepared Lean 4.32.0 project with Mathlib at `81a5d257c8e410db227a6665ed08f64fea08e997`.

`Patch.criterion` takes the overlap ordering, four-direction inequality and both estimates on A as hypotheses. Its H and G denote squared norms and k denotes the scaled variance ratio. It verifies their scalar combination. The operator estimates, geometry, counting, asymptotics and spectral interpretation remain informal.

GPT-6.3 Astra assisted with reasoning, counterexamples, Lean code and drafting. Independent review is pending.

## Release

20 December 2026 · [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) for the manuscript and notes · [MIT](../../LICENSE-MIT) for the original Lean source.
