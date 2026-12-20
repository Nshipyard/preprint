# A variance floor and a canonical source scale for the spatial Wilson action

**Research Director: Richardson Dackam**

Nshipyard · 01D · Preprint v1 · 20 December 2026 · Independent review pending

[PDF](paper.pdf) · [LaTeX](paper.tex) · [Citation](CITATION.cff) · [Lean sources](../wilson-variance/proofs/onset/lean/) · [Interactive example](https://www.nshipyard.com/research#wilson-response)

## Scope and prior work

The argument extends the weighted integration estimate of [01C, Sections 2–4](../wilson-variance/paper.pdf) to a time sum. See its [comparison with prior work](../wilson-variance/PRIOR_ART.md) for related bounds on plaquette generating functions. The crossing argument uses elementary convexity and symmetry. We make no priority claim for the argument or the criterion.

On a finite periodic lattice the first positive source strength that reaches a fixed response above one minimizes the proposed cost. The [threshold proof](../wilson-variance/proofs/onset/lean/Threshold.lean) gives the exact reduction. The [endpoint proof](../wilson-variance/proofs/onset/lean/Endpoint.lean) rules out the criterion at zero coupling. Whether the minimum vanishes at deconfinement remains open.

The [axiom reports](../wilson-variance/proofs/onset/logs/axioms.log) cover 32 declarations in the final seven modules. These include the exterior estimate, the weaker one-orientation count, the crossing and the cost reduction. The sharper counts and auxiliary example are manuscript calculations. In the critical modules, length indices start at zero for a physical length of four.

## Checks and limitations

An AI-assisted challenge asked whether divergent susceptibility alone suffices. The rare-event example in Section 3 has divergent susceptibility and divergent cost. Removing the rare term changes the cost asymptotics while preserving the leading susceptibility. This counterexample concerns an auxiliary law. The two-state interactive example uses R(h) = cosh²(h) to illustrate the optimization. Neither calculation models a critical Wilson lattice.

## Reproduce

Use the [companion setup](../wilson-variance/README.md#reproduce), including the YM_LEAN_BASE variable. From this directory run

```sh
set -e
for stage in closure upper critical onset
do
  bash "../wilson-variance/proofs/$stage/lean/check.sh"
done
tectonic paper.tex
```

AI assisted with research, formalization, checks and drafting. No independent assessment of originality or correctness has been completed. Manuscript and notes under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Original code under [MIT](../../LICENSE-MIT).
