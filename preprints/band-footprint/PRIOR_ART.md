# Scope and prior work · Version 1

This note presents a sufficient criterion using classical methods. We make no claim of historical priority. This comparison is an AI-assisted adversarial check, pending independent review.

## Can earlier methods recover the conclusion?

Yes, with an extra balance calculation and a projection. [Lee, Oveis Gharan and Trevisan, §4.1, equations (20)–(24) and Lemma 4.3](https://arxiv.org/pdf/1111.1055) use Gaussian dimension reduction for graph embeddings with spreading estimates. We use the embedding F with coordinates zᵢ. The one-dimensional Gaussian projection by itself need not have nearly constant modulus. The following alternative uses [Goemans–Williamson hyperplane rounding](https://doi.org/10.1145/227683.227684).

Normalize F pointwise to a unit vector U, choosing a fixed unit vector at zeros. Then ∥U−F∥₂² ≤ ε by (√w−1)² ≤ |w−1|. The square root of the Markov energy of U is at most √D + √ε by the triangle inequality and 0 ≤ I−T ≤ I. The matrix M = E[UUᵀ] has trace one and norm at most λ + ε because the pointwise operator norm of UUᵀ−FFᵀ is |1−w|.

Round to f = sign(g·U) with a shared standard Gaussian vector g. For two unit vectors at angle θ the disagreement probability is θ/π by rotation symmetry. This is at most half their Euclidean distance. Thus the expected Markov energy of f is at most √2(√D + √ε) by Cauchy–Schwarz on stationary pairs. For abstract operators apply the calculation to finite unit-valued simple approximations. The expected squared L² difference of rounded functions tends to zero by the same angle bound, so boundedness of I−T passes the estimate to the limit.

For **independent equilibrium points** the absolute sign correlation over g is |2 arcsin(U·U′)/π| ≤ |U·U′|. Hence the expected squared spatial mean is at most √tr(M²) ≤ √(λ + ε). These two estimates bound the expected squared projection loss by

    √(λ + ε) + √2(√D + √ε)/(1 − exp(−τm)).

For fixed m this vanishes. Choose signs attaining at most this loss and normalize their band projection. Its L² distance to the signs tends to zero, giving the claimed L¹ result by Cauchy–Schwarz. This alternative makes the link to existing techniques particularly close.

## Failure tests

- On N equiprobable points, take F(i) equal to the ith coordinate vector and T a mixture of identity and equilibrium redraw with redraw probability α → 0. Then ε = 0, λ = 1/N and D = α(1−1/N). A raw Gaussian projection has independent normal values. By the law of large numbers, even after normalization its squared density has L¹ discrepancy tending to E|g₁²−1| > 0. Nonlinear rounding addresses this failure.
- The rare bit in §4 defeats a conclusion based on slow relaxation alone. The unbiased product example passes all three hypotheses.
- A cutoff m tending to zero can exclude the whole source family. The denominator in the displayed bound records the loss. The argument supplies neither a result for every narrow band nor a physical mass gap.
