# Prior work and constants for the one-box criterion

[Supplement and Lean comparisons](COMPARISONS.md) · [Release 1.3](README.md)

The argument in this release is an alternative proof of a known implication. The constants below compare the criteria on the same normalized spectrum.

## 1. What is being compared

The sources for the comparison are [the v1.2 archive](https://doi.org/10.5281/zenodo.25764800), [the theorem and proof](https://github.com/Nshipyard/preprint/blob/6df83116717479e9bb3a2ba905d4ca0c11fab125/preprints/one-box/paper.tex), and [the earlier draft](https://github.com/richardsondx/yang-mills-one-box/commit/04f6fce9c833651acf2d68b0580b257b439f9780). The first draft is dated December 22, the first public repository commit December 25, the revised manuscript December 28 and the deposit December 29. November precedents suffice regardless of which date one uses. Dates of online manuscripts establish public availability, not peer review or independent discovery.

Fix the action and use d Euclidean directions. Let the transverse sides be 2L, and let Z(t) denote the trace at time t on that same slice. Use pᵢ = λᵢᴸ/Z(L), including multiplicities. Define

- U = −log p₀, the negative log of the largest thermal probability.
- V = 2 log Z(L) − log Z(2L) = −log Σ pᵢ², the order-two Rényi entropy.
- q = 1 − Σ pᵢ² = 1 − exp(−V), the purity defect.
- S = Σ_{i≥1} (λᵢ/λ₀)ᴸ = exp(U) − 1, where the sum removes exactly one top state.

Since p₀² ≤ Σ pᵢ² ≤ p₀, we have **U ≤ V ≤ 2U** and **q ≤ V**. The transverse sides stay fixed when comparing periods. A total defect involving the two isotropic hypercubes is a different quantity. In particular, a large V need not rule out the U test.

## 2. A direct implication from Maloney

[Matthew Maloney, November 28, 2026, version 1](https://doi.org/10.5281/zenodo.24628312), [PDF, pp. 3–5](https://zenodo.org/records/24628312/files/one_box_criterion.pdf#page=3). Read Lemmas 1–2, Proposition 3, Theorem 4 and Remark 5(ii). Although the title specifies SU(3), the argument requires only trace positivity and permutation symmetry and explicitly extends to other models. It retains gauge-invariant winding states. The published statement uses L ≥ 2.

Nshipyard's hypothesis U ≤ 0.0099 gives q ≤ 0.0198 < 1/48. Maloney's *seed-dependent* bound is stronger than the worst-case number in his abstract. With C = 1152/25 it gives

    L gₖ ≥ −log(C q) ≥ −log(0.912384) > 0.09169 > log(20/19) ≈ 0.05129.

If q = 0, the iterated defects are zero and the corresponding gaps infinite. The implication covers the same k ≥ 0 and the same coupling. Using the sharper q ≤ 1 − exp(−0.0198) is unnecessary. Maloney's displayed worst-case log(25/24) alone would not establish this comparison.

The inclusion of initial tests is strict even among symmetric positive trace families. At a chosen L, set Z(n₁,…,n_d) = 1 + exp(−c ∏ nᵢ), and choose c so exp(−c L(2L)^(d−1)) = s = 0.0102. Each direction has a two-level transfer with eigenvalues 1 and exp(−c times the transverse volume). Then U = log(1+s) > 0.0099 but q = 2s/(1+s)² < 1/48. This test of logical strength makes no claim of a Wilson realization.

### Derivation covering every dimension in the paper, including L = 1

Here is a self-contained check using the earlier proof method. It also addresses the period-one endpoint outside several printed statements. For normalized weights pᵢ, doubling time replaces them by pᵢ²/Σpⱼ². Thus

    q' = 2 Σᵢ<ⱼ (pᵢpⱼ)² / (1−q)² ≤ Φ(q) = q²/[2(1−q)²].

For one width 2r and time r, hold all spectators fixed. Write F(t,w) = log Z(t,w), P(t,w) = 2F(t,w) − F(2t,w), and R(t,w) = 2F(t,w) − F(t,2w). Direct cancellation gives

    P(r,4r) = 2P(r,2r) − 2R(r,2r) + R(2r,2r).

R ≥ 0 and R(2r,2r) = P(2r,2r). Exponentiation and the time bound imply q(r,4r) ≤ 1 − (1−q)²(1−Φ(q)) = 2q − q²/2 ≤ 2q whenever Φ(q) < 1. No infinite sum is rearranged with mixed signs. The squared-weight inequality follows by finite partial sums and monotone convergence.

Set M = 2^(d−1), x = 2B_d and C = M²/[2(1−Mx)²]. At all three thresholds Mx < 1/2. Widen d−1 times and double time once. Then qₖ₊₁ ≤ C qₖ² whenever qₖ ≤ x. Since Cx < 19/20, induction gives qₖ ≤ (Cx)^(2^k)/C. At period r = 2^k L the relative excited sum is at most qₖ/(1−qₖ), bounded by (Cx)^(2^k) since C(1−x) > 1. Each individual excited weight is bounded by that sum. Taking logarithms proves the Nshipyard conclusion with room to spare. The manipulations require only traces at the indicated integer lengths. Nshipyard assumes them also for length one.

| d | B_d | Mx | Exact Cx | Approximate Cx |
|---|---:|---:|---:|---:|
| 2 | 0.086 | 0.344 | 5375/6724 | 0.79938 |
| 3 | 0.030 | 0.240 | 300/361 | 0.83103 |
| 4 | 0.0099 | 0.1584 | 61875/69169 | 0.89455 |

### Independent route via an earlier all-dimensional theorem

[Daugherty, Ward and Ryan, December 20, Theorem E, pp. 3–4](https://doi.org/10.5281/zenodo.25452048) permits unequal lengths and directional tests. Set all base sides equal to L ≥ 2. By symmetry their initial maximum is exactly V. Their recurrence uses H(t) = −log(1−(exp(t)−1)²/2), A₀ = x, Aⱼ₊₁ = 2Aⱼ+H(Aⱼ), and Q = H(A_{d−1})/x. Substitute x = 2B_d. Upper bounds are

| d | A_{d−1} | Q |
|---|---:|---:|
| 2 | < 0.362 | < 0.581 |
| 3 | < 0.253 | < 0.701 |
| 4 | < 0.165 | < 0.813 |

These satisfy A < log 2. The other factor in their maximum is at most exp(x)−1 < 0.95. Consequently their eigenvalue ratio bound implies the claimed Nshipyard rate. The accompanying [check_prior.py](check_prior.py) uses rational upper bounds on the exponential and logarithmic tails with upward rounding. Run `python3 -I check_prior.py`. This checks the comparisons, not the underlying preprints or the existence of a physical starting estimate.

## 3. Further provenance and related work

The literature search covered arXiv, published and preprint literature, Zenodo records and their downloadable papers, GitHub revisions, MathOverflow and references in recent surveys. Search families included finite-size gap, purity bootstrap, directional Rényi entropy, torus doubling, Wilson transfer, one-box and single-scale criteria. We checked the primary arguments used for the implication above. Other reported theorems below are context, not assumptions of the comparison. No exhaustive priority guarantee is possible.

| Source | Relevant result and limits |
|---|---|
| [Gosset–Mozgunov](https://arxiv.org/abs/1512.00088), [Lemm](https://arxiv.org/abs/1902.07141) | Knabe-type criteria use finite-subsystem Hamiltonian gaps and frustration-free structure. Analogous purpose, different inputs. |
| [OpenAI, O(4), September 23, §2](https://github.com/openai/math/tree/main/preprints/Sharp-mass-bounds-for-the-two-dimensional-O4-model-September-23-2026), [Haldane, September 24](https://github.com/openai/math/tree/main/preprints/The-periodic-spin-one-Haldane-gap-September-24-2026) | The O(4) paper gives the rectangle identity (2.7). The spin-chain work and [Lu’s formalization](https://arxiv.org/abs/2611.11049) provide the purity-squaring lineage. These differ from the October Yang–Mills existence release. |
| [George et al., October 8, Theorem 5.2](https://doi.org/10.5281/zenodo.23227070), [Grover, November 5, §III, (13)–(14)](https://arxiv.org/abs/2611.07400), [Rémondière, November 16](https://doi.org/10.5281/zenodo.24287758) | Earlier multidimensional doubling tests. Total hypercube purity combines several directional factors. Their constants concern a different quantity. Rémondière also reports conditional Lean results. |
| [Bhattacharjee et al., v3, November 26](https://doi.org/10.20944/preprints202611.1282.v3) | One-cube SU(2) log-ratio condition at 1/4097. Use v3 for this comparison. The earlier v1 uses a window in its opening formulation. |
| [Maloney, November 28](https://doi.org/10.5281/zenodo.24628312) | Direct predecessor. The archive includes scalar Lean proofs, with the spectral passage on paper. |
| [Da Silva Junior, December 11](https://mathoverflow.net/questions/519597/a-doubling-inequality-for-log-partition-functions-of-a-compact-group-model-on-th) | Same directional V on the same box, 0.008 sufficient in the posted sketch. Its answer explicitly compares Grover’s test. |
| [SYLforge, December 12, §1](https://github.com/SYLforge/yang-mills-spectral-tests/blob/e58b838e257a447a712aac474d1b63fb23e01940/papers/one-box.tex) | The purity theorem states V ≤ 0.058 for L ≥ 256 gives 0.01/L on all larger rectangular sections. The separate information test has different hypotheses. |
| [DrEli7, December 24, Theorem 1.1(a)](https://github.com/DrEli7/yang-mills-lattice-notes/blob/18351fe44cc367ed89c6f04cd7cbbfc1679e993f/notes/purity.tex) | For L ≥ 3, V ≤ log(51/50) ≈ 0.01980263 covers U ≤ 0.0099 and the stated conclusion covers arbitrary larger rectangles. This postdates the dated Nshipyard draft. |
| [Lanciano, December 27, Theorem 7](https://doi.org/10.5281/zenodo.25680650), [Rémondière, December 28, pp. 16–17](https://doi.org/10.5281/zenodo.25730235) | Later comparisons, including larger thresholds, interpolated volumes and references to related Lean efforts. Dates matter for priority. |

## 4. What becomes easier and what does not

At fixed action this removes an infinite list of volume estimates. It also replaces explicit diagonalization by a ratio of finite integrals if the stronger V test is used. However the previous criteria already give this leverage. The Nshipyard U proof has an attractive direct use of full trace squaring and one retained top eigenvalue. It can serve exposition and machine checking. It is not a less demanding physical estimate than the direct predecessors.

The starting test already implies a large gap in units of the period. In 4D, S ≤ exp(0.0099)−1 ≈ 0.009949. Thus Lg₀ ≥ −log(exp(0.0099)−1) ≈ 4.61 for a positive second level, in addition to the bound on the sum of all levels. Varying a single observable or projecting out winding sectors does not control that sum. A proof of the mass gap in a selected continuum theory would not automatically supply this cutoff-uniform count.

For a precise separation take the symmetric family Z(n) = (1 + exp(−c ∏ nᵢ))^N. At any fixed spatial size the transfer levels have binomial multiplicities. For a sequence of spacings a with aL = R, choose c = am/(2L)³, m > 0, and let N grow. At width 2L the physical gap is m and at width 2^(k+1)L it is 8^k m. Yet U = N log(1+exp(−mR)) diverges. This is a counterexample to inferring the count from a uniform gap under the abstract assumptions alone. It is not a Yang–Mills counterexample.

For Wilson theory the charged estimate leaves gauge singlets, the open square shrinks physically, and the tick identity need not control all thermal states. At fixed physical R the one-box family still requires growing L at the inherited coupling. A valid continuum transfer must control the finite-period observables and their limits in the selected phase, with refinement before volume. Covering more torus shapes would solve only a geometry issue.

A benchmark for future work is a new quantitative, uniform estimate on the full invariant spectrum at bounded physical scale. For example, the supplement's V = 48 L³ times the signed seam integral allows the sufficient target V ≤ log(48/47) using Maloney, instead of V ≤ 0.0099 if only a positive dyadic rate is required. The larger allowance changes the constant, not the required L⁻³ cancellation. It does not supply that estimate.
