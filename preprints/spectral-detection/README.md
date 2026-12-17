## Nshipyard · Revision 0.5

**Research Director: Richardson Dackam**

[PDF](paper.pdf) · [Source](paper.typ) · [Citation](CITATION.cff)

Scalar theorems and sharpness criterion. Independent review is pending. Build the manuscript with Typst 0.15.2 and Libertinus Serif.

# Sharp Spectral Detection Bounds Under Deterministic Measurement Errors

[Seven-page manuscript v0.5](paper.pdf) · [Typst source](paper.typ) · [Exact checks](checks.txt)

Nshipyard research draft directed by Richardson Dackam. The bounds concern positive scalar spectral measures and deterministic errors. They require independent mathematical review and a broader priority search, particularly for extremal moment bounds and polynomial extrapolation. No experimental measurement or Yang–Mills application is claimed.

## Lean proof index

[Rebuild instructions](../../verification/README.md) · [Axiom reports and source hashes](../../verification/detection.json) · [Prior art](PRIOR_ART.md)

Run `python3 -B verification/replay.py --check detection` from the repository root with `LEAN_PROJECT` set to the pinned project. This checks all 32 Lean modules in a new temporary directory. The names below are in the `Detection` namespace.

| Paper | Lean entry point | Scope |
| --- | --- | --- |
| §1 | [sampling, energy_cut](lean/Sampling.lean) | Exponential tilting preserves support and gives the sampled moment ratios. The scalar spectral representation is input. |
| Theorem 1 | [visibility](lean/Visibility.lean) | A finite classifier with positive tolerance exists exactly under a common weight and margin promise. |
| §2 | [continuous_tests](lean/ContinuousTests.lean) | Without the promise, all readings in a fixed finite continuous family can be arbitrarily close. |
| §2.1 | [rigid](lean/Endpoints.lean), [interior_exists, interior_imitation](lean/Interior.lean) | Zero variance, relative interior for positive degree and exact gapless imitation. |
| Theorem 2 | [manuscript_two](lean/Contract.lean), [detector_cutoff](lean/Extrema.lean) | A greatest outer mass over actual probability measures and its hyperbolic formula. |
| §3.1 | [gapless_match](lean/Gapless.lean), [equality_support, avoid_zero](lean/Endpoints.lean), [contact](lean/Contact.lean) | Subcritical imitation with no atom at one, support at equality and arbitrarily close records without a zero endpoint. |
| Theorem 3 | [sharp_noisy](lean/Sharp.lean), [sharp_near_zero](lean/Stability.lean) | Attainment under the sign test and a neighborhood of stable errors. The zeroth error is zero. |
| §4.2 | [saturation](lean/Converse.lean), [sign_necessary](lean/Equality.lean) | Equality forces all moment differences and opposite contact sets. |
| §4.2 | [nodeRow_antitone](lean/NodeRows.lean), [left_node_iff](lean/LeftNode.lean) | Coefficient ordering on the nonnegative grid and its reduction to one linear inequality. |
| §4.2 | [sharp_region, outside_region, unique_pair](lean/Boundary.lean) | Exact characterization of attainment, strict failure for each feasible pair outside the region and uniqueness of both laws at equality. |
| §4.2 | [maximum_exists, strict_supremum](lean/Attainment.lean) | A maximizing pair exists for nonnegative radii. Outside the sharp region the actual supremum lies strictly below the formula. This gives no numerical size for the difference. |
| Proposition 4 | [proposition_four](lean/Boxes.lean), [compact_body](lean/Bodies.lean) | Both directions for an arbitrary decision rule and a separating polynomial. Set the zeroth box radius to zero for the paper. |
| Proposition 5 | [edge_limit, mass_limit](lean/Laplace.lean), [dyadic_sum, proposition_five](lean/Dyadic.lean) | Nonzero positive measure, support bounded below, finite Laplace integrals at all positive times. Series convergence, equality, nonnegativity and the bound follow. |
| §5.1 | [levy_transform, power_transform](lean/Gaussian.lean), [physical_example, stretch_diverges, power_loss](lean/Stretched.lean), [log_ratio, shifted_edge, finite_pass](lean/Future.lean) | A positive representing measure and a prescribed edge. Any finite list can pass a proposed bound above five with unbounded future loss. |
| §§2.1 and 6 | [uniform_moment, two_lags, three_lags, first_lag](lean/Examples.lean), [cubic_cost, noisy_example](lean/Cubic.lean) | Exact moment identities, the continuous tail and padding, the small-error optimum and failure of the sign condition at 1/50. |
| §4.2 and opening example | [Announcement.lean](lean/Announcement.lean) | Exact range through 5/2872, maximum 371/3375 at error 1/1000, 10% attainable iff error ≥ 7/9680 and rounding. |
| Illustrative construction | [Witness.lean](lean/Witness.lean) | 1,210 lights per panel with 121 slow lights on B. The shared report is the midpoint of each pair of totals. Separate from the 27-light exact example. |
| §6.1 | [silent_sector, total_projection](lean/Observation.lean) | Block-diagonal observations and the dense-span argument for a bounded map. |

[Detection](lean/Detection.lean), [Laws](lean/Laws.lean) and [Matching](lean/Matching.lean) provide finite algebra, integration and interpolation. The code starts after the spectral theorem supplies the measure. It does not construct an interacting theory. Formal verification leaves correspondence to the manuscript, attribution and novelty for independent review.

## Manuscript and experiment reproduction

Compile with Typst 0.15.2 and Libertinus Serif. The numerical examples use Python 3 with the standard library. Set EDGE, HEUREKA and HANDOVER to the indicated repositories. Use the pinned Handover revision for the checker.

- EdgeScope 42377707a9213bb0917ad8b8eca86a91cf35646c. The verifier binary digest is enforced by checks.py.
- Heureka daf0a0dd0b8436f5b093dc9486a19ce44023c16c.
- Handover dc0fbc3b3e35419785581116eeb30e7a7be0253e, upstream HEAD at execution. The research checker accepted the graph and rejected a copy missing the frontier audit.

```sh
typst compile paper.typ paper.pdf
python3 checks.py "$EDGE" | diff -u checks.txt -
```

EdgeScope ran in probes 3 and 14. The pure exponential control returned unresolved. Its uniqueness follows separately from variance zero. The outer atom triggered a conditional cutoff violation. The other checks use rational arithmetic. Probe 9 uses Simpson integration, exact here because the degree is at most three. The first uniform-tail candidate at weight 1/27 failed, since its positive interpolation weights sum to 13/12. The revised example at 1/54 is feasible. These checks test examples, not the general proofs. The Forge referee stopped at 15 with the parent unverified.

## Testing the boundary

Run `python3 -B first_node.py` and compare with [the recorded output](first_node.txt). The 240 rational grid cases check coefficient ordering, signs and changes of regime. Only the final two grids give Chebyshev thresholds. They recover 1/64 at degree two and 5/2872 at degree three for the stated geometry. See the [priority assessment](PRIOR_ART.md) for the relationship to optimal design.
