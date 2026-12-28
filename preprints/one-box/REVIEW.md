# Review of the one-box transfer

This version revises the [December draft and review packet](https://github.com/richardsondx/yang-mills-one-box/tree/d70435bc03cbb1596233671c12d33f007a018700). The earlier AI critique preceded the sharpening. This review is AI-assisted and includes an alternative derivation, exact rational checks and a replay of the companion lemmas. No external human assessment, journal acceptance or independent novelty finding is claimed.

## Objections and dispositions

1. **Wilson applicability.** Positivity needs a specified action and state space. Section 3 constructs the operator for compact Lie groups with a finite-dimensional unitary representation and nonnegative coupling. The proof keeps the gauge projection in the trace. Retuning on exchanging axes would invalidate the comparison.
2. **Time doubling.** Squaring the entire normalized trace would leave a linear error. Remove one maximal state before squaring. A second maximal state alone gives an excess of at least log 2, excluding it from the hypothesis.
3. **Vacuum correction.** The earlier proof needed a large-width limit. Taking a ratio at the same width cancels the vacuum normalization exactly.
4. **Width growth.** In the numerator the exchanged trace is bounded above by a squared trace. In the denominator retain one eigenvector for a lower bound. These directions give the required upper bound even with arbitrary fixed spectator widths.
5. **Sharpening.** The earlier numerical grid check of monotonicity of a quotient did not prove contraction. Section 2 uses rational upper bounds and an increasing function only on a proved interval. No extrapolation from sampled points is needed.
6. **Composition.** Successive columns change one width at a time. The time direction changes only after the last spatial step.
7. **Gap extraction.** The threshold endpoints are included. The common multiplier 19/20 yields a conservative uniform lower bound, including the first box. A vanishing excited trace gives infinite gap without taking log zero.
8. **Range.** The conclusion covers dyadic spatial widths. Interpolation and optimality are outside the claim. The trace ratio test is sufficient since the sum of squared probabilities cannot exceed their maximum.
9. **Limits.** A vacuum gap alone does not supply a uniform thermal trace estimate over arbitrary space-time aspect ratios. The earlier broad correlation-limit statement is omitted.
10. **Strong coupling and numerics.** The cited strong.py was absent from the public packet. The graph enumeration, pressure estimates, pilot data and numerical strong-coupling endpoint are excluded. No such input is needed for the theorem.
11. **Continuum condition.** Geometric contraction would imply crossing. Its Wilson-theory premise at fixed physical scale remains open. No solution to the continuum mass-gap problem follows here.

## Prior work

The manuscript cites the Wilson transfer construction and related tensor renormalization results. Another comparison is [Gosset and Mozgunov on local gap thresholds](https://arxiv.org/abs/1512.00088), extending the Knabe approach. Their input is a local spectral gap for frustration-free spin systems. The present input bounds the summed excited trace on a periodic box. Neither comparison establishes priority. A specialist may know an equivalent trace argument.
