# Prior work and checks

The diagonal critical Ising decay is an external input. See D. Chelkak, C. Hongler and K. Izyurov, [Conformal invariance of spin correlations in the planar Ising model](https://arxiv.org/abs/1202.2838), for the full-plane normalization and discussion of Wu’s diagonal asymptotic. The paper uses the exponent 1/4. It does not derive the critical exponent.

The calculation combines a designed local gauge weight, a hidden-spin expansion and the effect of independent central noise on disjoint plaquettes. The coefficient r⁸ comes from eight distinct links. No priority claim is made for the construction, the character calculation or the combination.

## Challenges and limits

- A path followed immediately by its inverse gives the identity even after noise. The argument uses disjoint simple plaquettes and cannot be applied by counting traversals of a repeated link.
- At zero tilt the multiplier vanishes. For a sequence of varying tilts the positive fixed multiplier need not give a uniform bound.
- The [finite control](checks.py) enumerates all 512 spin assignments on a three-by-three graph. It compares the edge expansion with the endpoint correlation formula, and checks a quadrature against the modified Bessel ratio. This test cannot establish the infinite-volume limit.
- The action treats a particular plane differently from other directions. The example supplies no conclusion about isotropic Wilson equilibrium. The reflection discussion concerns specified site reflections of the input only.

These are AI-assisted checks. The infinite-volume construction, Ising input and reflection argument await independent review.
