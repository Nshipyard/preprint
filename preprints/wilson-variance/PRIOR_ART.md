# Originality review

**Decision** — priority unresolved. No reviewed source was found stating the same all-coupling inequality for an arbitrary signed spatial plaquette array at two distinct times. This means only that the inspected set did not supply the theorem. It does not verify that the result is new. No independent review was available.

## What to compare

To subsume the new statement a source should control the smallest eigenvalue of the two-time second-moment form on distinct real half-traces, for all coefficients, at all finite couplings with bounds uniform in the box and nonzero time separation. An estimate with a stronger lower constant, or an immediate specialization with the same scaling, could defeat priority even under a different name. The proposed mechanism combines the mixed norm identity, a second weighted integration by parts on opposite links, and the reduction from twenty to nineteen. The earlier local manuscript already contains the weaker estimate and conditional-variance argument. It is the baseline for this review.

| Source | What is shared | What still needs comparison |
|---|---|---|
| [Shen, Zhu and Zhu, version 1, Lemma 4.1, equations (4.2)–(4.4), Theorem 1.4](https://arxiv.org/pdf/2204.12737v1) | Differentiating Wilson words by Lie algebra insertions and bounding the action Hessian are established. | Their Poincaré bound in a small-coupling regime is an upper bound on variance in terms of a gradient. The direction of the present coefficient inequality is different. |
| [Linkwise forced-Hessian manuscript, Theorem 4.1 and Lemma 6.6](https://rstation.ai/problems/yang_mills/papers/11) | The paper works link by link with gauge-invariant Hessians, Bochner's formula and interacting action blocks. | The Hessian used for improved curvature is a close methodological antecedent. A curvature bound alone gives no two-slice coefficient lower bound here. The claims in that manuscript were not independently audited. |
| [On Yang–Mills Stability Bounds and Plaquette Field Generating Function, Theorems 3 and 4](https://arxiv.org/pdf/2205.07376) | Uniform free-energy and plaquette generating-function estimates. | Upper control of generating functions alone does not force a lower covariance eigenvalue. Check conventions for the plaquette field and group. |
| [Plaquette-plaquette correlations in the SU(2) lattice gauge theory](https://inspirehep.net/literature/155027) | Direct Monte Carlo study of plaquette correlations. | Abstract comparison only. Finite measurements cannot resolve an all-coefficient uniform inequality. |

## Coverage limits

The Heureka Priority Atlas snapshot has two Crossref lanes of 50 records each, with possible overlap. OpenAlex returned no hits and the zbMATH lane failed. Web searches also covered lower variance bounds, reverse Poincaré, SU(2) plaquette fluctuations, covariance nondegeneracy, linkwise Hessians and Schwinger–Dyson methods. No claim of exhaustive bibliographic review or referee approval. This snapshot originates in the preceding review and is retained for the limited coverage it documents.

Before asserting novelty, compare lower variance bounds for local functions of Gibbs fields under compact spin laws and check whether a published general theorem gives the same dependence after inserting the local Wilson features. Review of the quaternion constants should be independent of the priority assessment.

## Follow-up for the all-coupling formalization

The manuscript now states the bound with numerator 8M and denominator (7/2 + 6β)(143/4 + 82β). The new Lean work supplies the periodic instantiation, ordered product, complex variance and normalization. These additions do not settle priority. I revisited the three manuscript references and searched for lower covariance bounds for Wilson plaquettes, two-slice half-traces and variance lower bounds for Gibbs fields. I did not identify a source proving this estimate. A general result giving the same scaling on specialized compact-spin observables could still be relevant. No exclusivity or first-proof claim is warranted.
