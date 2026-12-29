# Supplement and Lean comparisons

[Main theorem and constants](PRIOR.md) · [Release 1.3](README.md)

These comparisons cover the mathematical results and Lean sources originally distributed with [v1.2](https://doi.org/10.5281/zenodo.25764800). Version 1.3 retains those arguments and proof files. We make no priority claim.

## 1. Thermal count and two-period interpolation

**Established.** With one leading state removed, X is the negative logarithm of the largest probability and V is the second Rényi entropy. The inequalities follow immediately by bounding the sum of squares above by the largest probability and below by its square. [Maloney, November 28](https://doi.org/10.5281/zenodo.24628312) uses the equivalent purity defect. Equal weights, degeneracy, and the N-fold excited level on page 4 are checks on scope. A multiplicity warning is justified but elementary.

**Exact prior special case, including the integration path.** [Kévin Rémondière, December 25, §6, equation (2)](https://doi.org/10.5281/zenodo.25628353) modifies one temporal layer in A and two in B, separated by one original period. Both use the same coefficient κβ. The logarithmic combination vanishes at zero coupling. Take his spatial side to be 2L, his duration d to be L and set b = κβ. In the SU(2) convention his layer sum is M(1−dᵢ), averaged over the two layers for B. Consequently

    2β ∫₀¹ (⟨S⟩A − ⟨S⟩B) dκ = 2M ∫₀ᵝ (d₂ − d₁) db.

This checks the sign and both factors of two. The operator explanation via rank one and extension to a normalized unitary character are useful presentations. The mechanism is unchanged for any integrable differentiable family with this factorization. The earlier [two-seam covariance note](https://github.com/anaxia-research/anaxia/blob/76ed0a7/docs/ANN-YANG-MILLS-REPLICA-SEAMS.md) is related. The single-parameter equation above is the decisive comparison. Neither equality requires a sign on the integrand. Multiplying out 2M = 48L³ gives the stated 99/480000 target. No estimate of that size follows.

## 2. Open SU(2) square

**Exact prior conclusion in a stronger theorem.** [Brandon Yates, December 23, Theorem 1, Corollary 2(ii) and §6](https://doi.org/10.5281/zenodo.25582742) treats filled planar graphs and explicitly evaluates a single plaquette. Take four unit link weights, one unit face weight, γ = β. His face matrix is [4]. Thus 2 sinh(ω/2) = 2, exp(−ω) = 3 − 2√2. The gauge-invariant excitation is quadratic because there is no invariant linear vector in the SU(2) adjoint representation. Hence the ratio is

    exp(−2ω) = (3 − 2√2)² = 17 − 12√2.

This matches the odd Hermite spacing of the radial sine calculation, including the projection. Yates obtains trace-norm convergence in suitable coordinates and sector limits. The supplement gives a direct character expansion, Bessel-tail domination and Hilbert–Schmidt argument in a different realization. The proof may be useful pedagogically. The number, physical sector and limiting result are already explicit. A Hamiltonian one-plaquette calculation alone would have been insufficient precedent because the time discretization matters. The fixed four-link limit gives no growing-box estimate.

## 3. Reflected tick

**Elementary identity with a potentially distinctive presentation.** We found no exact earlier occurrence of the full indexed formula in the sources checked. The mechanism can be identified without the Wilson model or even the commutator assumption. In an eigenbasis of T the summands of Vᵢ are

    |K_uv|² λᵤ^(2t+2i) λᵥ^(2b−2i).

Their second differences are exactly the terms of ‖Nᵢ−Nᵢ₊₂‖², with factors |K_uv|² λᵤ^(2t+2i) λᵥ^(2b−2i−4) (λᵤ²−λᵥ²)². The permitted range has no negative exponent. Summation and the two reflected endpoint equalities give the factor 2. Any bounded skew-adjoint K works. Even just symmetry of |K_uv| suffices. Trace-class T and the stated positive powers justify the sums. This is a discrete curvature identity for a sum of exponentials.

A second identification uses the [Wigner–Yanase–Dyson skew information](https://arxiv.org/abs/1209.0546). Put Z = Tr T^(2(t+b)), ρ = T^(2(t+b))/Z, H = iK and p = (t+i)/(t+b), with i in H denoting the imaginary unit. Then

    Vᵢ/Z = Tr(ρᵖ H ρ^(1−p) H) = Tr(ρH²) − Iₚ(ρ,H).

This identifies the underlying function, without attributing our exact telescope to that paper. [Shen, December 21, equation (50.2)](https://doi.org/10.5281/zenodo.25485765) gives a related squared-commutator trace difference. It does not establish the general indexed identity. For T = diag(1,r) and J swapping the two states, Vᵢ = (1−rˢ)²(r^(2b−2i)+r^(2t+2i)). As r approaches 1 the normalized loss approaches zero at any fixed n. This is an identity for one insertion. No lower bound on the physical loss or totality of the insertion follows.

## 4. What the charged estimate contributes

**The score bound has direct precedents.** [David Shen, November 30, §26, “What dissipation of color does control”](https://doi.org/10.5281/zenodo.24692288) gives the same inverse square-root bound for the matrix Fourier coefficient of a six-staple conditional density, with denominator 6 dim(G) β in his metric. His [December 21 paper, §16](https://doi.org/10.5281/zenodo.25485765) reuses the technique. The relevant match is the conditional density of one temporal link with its neighbors fixed, not just a formal resemblance between two Laplacian inequalities.

**The passage to charged energies also has a precedent.** [Yoshihiro Takada, December 27, §4, equations (4.1)–(4.3) and Lemma 4.1](https://doi.org/10.5281/zenodo.25668413) conditions temporal links and bounds a charged eigenvalue using a matrix score inequality. The lemma works on products of compact groups. The applications are SU(3) static sources. To recover our scalar estimate take one vertex, set A = D I, D = Cβ, and use the Casimir relation. The score covariance is bounded by D we since its trace is bounded by D. His inequality becomes

    (c/D) ‖m‖² ≤ 1 − ‖m‖².

The conditional coefficient norm thus has our bound. One may test a top vector in the isotypic space, take its pointwise vector norm, and compare the resulting scalar quadratic form to the vacuum operator norm. Alternatively the supplement performs that comparison for a whole bilinear form via the isometric lift f ↦ f(gx). Averaging one endpoint is a contraction and the nonnegative top state survives gauge averaging. Both arguments keep the volume out of C because only incident temporal factors vary. The exact generality of our operator formulation, including bounded degree and the identity-component qualification, may be convenient. The sources already supply the essential mechanism. We present this as a corollary with a direct proof.

**Constants in SU(2).** The coordinate Laplacian on the unit three-sphere gives C = 3d. That first constant can even be improved by applying the earlier matrix lemma directly. In any unit Lie algebra direction, a great-circle coordinate has second derivative minus itself. Thus the directional Fisher information is at most dβ and A = dβ we works when d > 0. With c ≥ 3 this gives (1+3/(dβ))^(−1/2). The supplement's last estimate is stronger still. The conditional field is a translated zonal exponential of strength z ≤ dβ. [Eriksson, November 29, Theorem 4.1, (15)–(16)](https://doi.org/10.5281/zenodo.24644543) gives the very same Bessel multipliers and consecutive-ratio bound. See also [Hornik and Grün on Amos-type bounds](https://research.wu.ac.at/ws/portalfiles/portal/19822257/1-s2.0-S0022247X13005374-main.pdf). Taking the first ratio and using that subsequent ratios are below one gives, for x = dβ > 0,

    Iⱼ(z)/I₁(z) ≤ x/(3/2 + √(x²+9/4)) < x/(x+3/2)     (j ≥ 2).

At z = 0 the nonconstant multiplier vanishes by Haar orthogonality. Powers follow by invariance. Thus the simpler rational factor is a relaxation of an available bound. At logarithmic running and q of order 1/a the exponent diverges by q/β → ∞. The mechanism has no contraction at c = 0.

A local gauge charge differs from center flux in a physical winding state. [Yates on omitting Gauss's law](https://doi.org/10.5281/zenodo.25565846) studies the unprojected thermal count. [Simon and Yaffe](https://doi.org/10.1016/0370-2693(82)90815-2) control Wilson loops. Neither is by itself the precise norm theorem above. The open count uses the invariant transfer from the start.

## 5. Lean priority and actual scope

We compared declarations, assumptions and conclusions. Earlier code was inspected at source level. We did not rebuild third-party packages. Their toolchains and advertised proof checks are their own.

| Earlier source | What overlaps | Decisive difference |
|---|---|---|
| [4Y-M v5.3.0, November 13](https://doi.org/10.5281/zenodo.24210329) | OneScale.lean and CountSectors.lean check count and scale inequalities and sector arithmetic | This comparison does not identify a full proof of our specific spectral iteration there. |
| [Maloney, November 28](https://doi.org/10.5281/zenodo.24628312) | RectangularPurity.lean checks one_rectangle_propagation, quadratic bounds and numerical thresholds | Our development formalizes additional steps from summable levels and axis symmetries. |
| [Rémondière, December 25](https://doi.org/10.5281/zenodo.25628341) | SmallBoxSU2D4.lean includes GramExp.exp_gram_posSemidef, Haar.boite_entiere and RaccordHaar.vers_transfert near line 20542. A Wilson small-box premise implies a transfer conclusion on large slices | Concrete SU(2), different sizes, constants and proof. This rules out broad claims of the first Lean Wilson small-box criterion. |
| [Rémondière, December 28 at 02:48 UTC](https://doi.org/10.5281/zenodo.25703390) | Statement4D.lean, CheckStatement4D.lean, OneBox4/Operators.lean include a twist-free theorem using summable squared spectra, operator data, compactness and a Hilbert basis | His untwisted test uses periods 3n/2 and 2n, n divisible by four. His conclusions include all larger even widths. The hypotheses differ. |
| [Rémondière, December 28 at 10:04 UTC](https://doi.org/10.5281/zenodo.25706991) | StatementGrand.lean and CheckGrand.lean include SU(2) ratio, memory and cut criteria | The cut test compares closed, once-cut and twice-cut boxes. This is distinct from formalizing integration along a continuously varied coupling. |

### What our files add

* **Eight original companion reports.** Inputs.casimir proves a finite-size correction statement. The name does not denote the score estimate for a Lie group. OneBox and Sharp cover finite sums, width algebra and iteration. These files provide proof components.
* **Verification 1.1.** SectionTwo.dimensionTwo and dimensionThree are rational barrier certificates. The full spectral result here is four-dimensional. Spectrum, Four and Partition start with a distinguished positive top level and a nonnegative summable sequence indexed by ℕ, allowing ties. Boxes.gap starts from X. gap_from_Z starts from V and three exact swaps at all positive integer lengths. Its conclusion covers every positive listed excited level along dyadic widths. A readable proof in this particular normalization, including L = 1 abstractly, is useful. The earlier spectral and operator results preclude a broad first-formalization claim.
* **Wilson construction.** WilsonForm.positive integrates a finite-feature exponential Gram kernel against continuous real tests by dominated convergence. Gauge, Links, Character, Adj, Haar, Operator, Transfer and Linear give the vertex projection, character representation, symmetric nonnegative pairing, invariance under the stated assumptions, and continuous-function real linear map. This reusable presentation for general compact group data is the clearest software distinction We found. The earlier finite Gram proof and concrete SU(2) implementation overlap in purpose. We found no basis for claiming priority for every general lemma. No declaration connects this map to Levels by an L² spectral and periodic trace theorem. The time-cycle equality is pointwise.
* **Supplement.** Count.lean’s collision and twoPeriods (namespace OneBoxV1) are algebraic trace identities. Interpret the count at positive periods. The Lean equalities even at zero use totalized operations. chargedSquare assumes the score inequality. Tick.telescope assumes the midpoint pairing and endpoint symmetries in a real inner product space. Tick.physical assumes the quantitative lower bound called paid. The four other Tick lemmas cover scalar signs, a fraction, vanishing under rescaling and cancellation. The files contain no derivation of that lower bound. No Lean proof of Wilson differentiation, the conditional score estimate, character bound, operator tick realization or square limit is present.

**Fresh replay.** [Log](replay-v1.3.log). The pinned Mathlib checkout at fc4f59e and its dependencies passed the runner's revision checks. Lean 4.36.0 with warnings as errors recompiled the verification modules, nine supplement reports and three original companion files. The placeholder scan passed. The 56 verification reports matched the recorded output, nine supplement and eight companion reports used only subsets of propext, Classical.choice and Quot.sound. These are 73 declaration reports including supporting lemmas. They do not establish priority or validate the unformalized mathematics.

## Search limitations

Searches used Zenodo metadata, deposited PDFs and Lean archives, public code, arXiv and journal sources, including equivalent descriptions by purity, static sources, conditional Fourier coefficients, temporal seams, skew information and planar spectra. We verified archive or document checksums against Zenodo metadata for the central comparisons. Exact first use of the reflected telescope and the most general operator formulation remains unresolved. We could not independently inspect §20.6 of the earlier [Bhattacharjee et al. v2](https://doi.org/10.20944/preprints202611.1282.v2) cited by Takada for charged separation. We did not count that secondary reference as a direct match. No exhaustive priority or independent peer-review claim follows.
