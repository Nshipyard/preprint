"""Exact rational certificates for the width and time steps of Theorem 1."""
from fractions import Fraction as F

q = F(19, 20)
for d, row in enumerate(((860, 2070), (300, 630, 1410), (99, 201, 412, 870)), 2):
    bounds = [F(n, 10000) for n in row]
    if len(bounds) != d or not 2 * bounds[0] <= q:
        raise ValueError(d)
    for x, y in zip(bounds, bounds[1:]):
        error = (y / (1 - y)) ** 2
        if not (0 < 4*x < F(1, 2) and 0 < y < F(1, 2) and 4*x <= 2*y - error):
            raise ValueError((d, x, y))
    if error > q * bounds[0]:
        raise ValueError((d, error))
    print(f"d={d} final upper bound {error} <= {q*bounds[0]}")
