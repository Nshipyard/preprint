# Counting states on one Wilson box

[Zenodo v1.3 · DOI 10.5281/zenodo.25766825](https://doi.org/10.5281/zenodo.25766825) · [Citation](../CITATION.cff) · [v1.2 AI review](../AUDIT.md)

[Supplement 1.3 PDF](supplement.pdf) · [Source](supplement.tex) · [One-box paper](../paper.pdf) · [Lean replay](replay.log) · [Verification 1.1](../verification/)

**Conditional finite-volume criterion.** See the [prior results for each argument](../COMPARISONS.md). The conditional theorem propagates a thermal bound along spatial doublings. The missing estimate is a uniform upper bound of 0.0099 on twice the log partition function at period L minus the log partition function at period 2L, on the same spatial box of width 2L at the inherited coupling. This sufficient condition counts all states with multiplicity. The physical gap remains open.

| Argument | What was checked | Remaining scope |
|---|---|---|
| Two periods, p. 1 | [Count.lean](Count.lean) proves the collision and log identities on summable levels. [Partition.lean](../verification/Partition.lean) gives the conditional gap. | The Wilson layer interpolation and differentiation are paper proofs. The uniform integral bound is open. |
| Charged bound, p. 2 | `chargedSquare` derives the squared contraction from the score inequality. | The score inequality, group analysis and SU(2) sharpening are analytical. Gauge singlets escape this argument. |
| Tick identity, p. 3 | [Tick.lean](Tick.lean) proves the telescope from the reflected norms and inner products, its scaled implication and four supporting lemmas. | The operator realization is analytical. No positive uniform scaled loss follows. |
| Weak coupling, p. 3 | The open SU(2) square has limiting eigenvalue ratio 17 − 12√2 by the analytical kernel calculation. | The square has four links. No fixed-physical-width limit follows. |

Page 4 tests degeneracy, multiplicity and a missed excitation. The original [review](../REVIEW.md) applies to v1. AI assisted with derivation, writing and proof checks. Page 5 compares the derivations with earlier work. Independent specialist review is pending.

## Reproduce

Use [the pinned setup](../README.md#companion-lean-checks). From this directory run

    sh replay.sh /absolute/path/to/mathlib
    tectonic supplement.tex

The runner scans the one-box Lean sources for placeholders and explicit axioms, rebuilds verification 1.1 and both supplement modules with warnings fatal, and checks 56 plus nine axiom reports. The saved log omits the temporary directory. Only subsets of propext, Classical.choice and Quot.sound occur. The eight older v1 declarations have separate replay instructions in the pinned setup. These checks trust Lean and its built dependencies.

Manuscript and notes © 2026 Nshipyard under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Original code under [MIT](../../../LICENSE-MIT).
