# Loss of information on sparse networks of thin Wilson paths

## Nshipyard · Revision 1

**Research Director: Richardson Dackam**

[PDF](paper.pdf) · [Source](paper.typ) · [Citation](CITATION.cff) · [Prior work and challenges](PRIOR_ART.md) · [Lean source](Strip.lean)

Independent review is pending.

For a fixed network with enough separated links used exactly once, the joint path readings approach independent Haar draws under the growth conditions in Section 4. The signed case bounds detector expectations. The proof gives no conclusion for complete boundary data.

## Reproduction

Run `typst compile paper.typ paper.pdf` with Typst 0.15.2 and Libertinus Serif.

In a Lean 4.32.0 project with Mathlib at `81a5d257c8e410db227a6665ed08f64fea08e997`, copy Strip.lean to the project root and run `lake env lean -DwarningAsError=true Strip.lean`. Inspect the six axiom reports.

Only the scalar rearrangement in Section 2 is directly covered by `Strip.fisher`. Substitute D = R²βC, V = 1 and W = ‖w‖². Its input inequality comes from the handwritten argument. The other declarations are auxiliary inequalities. The conditional independence, representation estimates, joint detector bound and limiting argument rely on the manuscript.

GPT-6.3 Astra assisted with drafting, proof development and scalar formalization. AI checks do not establish priority or independent peer review.

## Release

20 December 2026 · [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) for the manuscript and notes · [MIT](../../LICENSE-MIT) for the original Lean source.
