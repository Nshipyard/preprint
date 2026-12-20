# Comparison and adversarial checks for revision 1

## Closest comparison

[Lemm and Xiang, arXiv:2112.07756, §§3.2–3.4](https://arxiv.org/pdf/2112.07756#page=9) give translated weighted squares, decreasing overlap estimates, edge classes and a degree-two correction. Their equations (3.4)–(3.9) and Lemma 3.2 are the starting comparison. In our notation their four overlap classes correspond to the diagonal, collinear, transverse parallel and perpendicular coefficients 1, c + δ, c and (1 + c)/2.

The Priority Atlas comparison found a partial reconstruction. The key change is the conflict graph. Opposite edges of a Wilson plaquette share an action term even though their endpoints are disjoint. Keeping parallel conflicts inside direction squares avoids assuming a sign for those products. The other change is the lower estimate from conditional variance with the exterior fixed. The argument may be a short adaptation of existing methods. No priority or best-constant claim is made.

## Attempts to break the argument

These are AI-assisted mathematical checks. Independent review is pending.

- **False positivity.** For unit vectors with inner product q strictly between zero and one, the anticommutator of their rank-one projections has eigenvalue q² − q on their difference. Hence projection algebra alone cannot justify dropping parallel conflicts. This is an algebra check only.
- **Smallest patch.** At R = 2, the profiles are (1,1)/√2 and (1,2,1)/√6. The transverse overlap is 1/2, the mixed square 3/4 and the collinear overlap 2/3. Treating every parallel overlap as at most 1/2 fails. The degree-two correction covers the excess 1/6.
- **Normalization.** For independent links and a centered one-link function, the ungrouped orientation estimate with the diagonal term removed fails at R = 3 since c + 2δ < 1. The paper retains that term.
- **Scope.** The twelvefold comparison is with the direct pair estimate derived in §2 on identical weights. It is neither a comparison against the published Lemm–Xiang constant nor evidence for a physical mass gap. A uniform lower bound on the variance ratio and transfer to physical time remain open.

The checks above and the geometry in the manuscript are informal. Only the final scalar implication is included in the Lean file.
