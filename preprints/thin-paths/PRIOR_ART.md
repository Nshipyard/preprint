# Comparison and stress tests

## Closest identified argument

Sourav Chatterjee, [A probabilistic mechanism for quark confinement](https://arxiv.org/pdf/2006.16229), §12, Lemmas 12.1–12.3, supplies the conditioning precedent and contraction for a fixed representation under upper and lower density bounds. Selecting separated links on one side of a rectangle already exploits the plaquette incidence structure. We claim no priority for this device or the Peter–Weyl decomposition.

To test whether this already gives the result, write each conditional law as a mixture with Haar weight exp(−βB). Given the unmarked links these choices can be independent. A single Haar draw on a path makes the entire product Haar. A union bound and the absolute signed normalization give error at most 2KM(1−exp(−βB))ⁿ. This recovers joint erasure for fixed β and fixed K,M. If β=s and n grows as s³ with B positive, the power tends to one. This failure concerns the estimate alone.

The manuscript combines a derivative estimate uniform over nontrivial representations with a joint bound for arbitrary bounded detectors. The resulting exponent scales as n/β at large β, enough to overcome the initial density cost in the stated regime. A prior derivation by other methods remains possible. This comparison establishes no claim of first discovery.

## Adversarial checks by AI during preparation

- Duplicating a path keeps each marginal intact but destroys product independence. Count occurrences across the entire array in either orientation.
- Weighting by the product's own half-Haar event biases its law. Require the preparation to depend only on unmarked links.
- A signed preparation with near-zero mean can overwhelm decay. Retain K explicitly and check its growth in any application.
- Check the factor two by averaging the squared displacement of a vector over Haar. The cross term integrates to zero only off the trivial representation. Convolution acts on that complement after subtracting the constant density.
- A periodic grid may have no admissible stride of the suggested size. The example applies along compatible periods. The theorem itself requires actual marks.

No independent human review is recorded. The argument concerns selected observations at each spacing. It does not construct a continuum field or imply a physical mass gap.
