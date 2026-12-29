"""Exact sufficient inequalities for the one-box priority comparison. Python 3."""
from fractions import Fraction as F
from math import factorial, ceil

def exp_minus_one_upper(x):
    # Terms following x^8/8! have successive ratios at most x/10 after x^9/9!
    assert 0 <= x < 1
    return sum(x**k / factorial(k) for k in range(1, 9)) + x**9 / factorial(9) / (1 - x / 10)

def H_upper(x):
    z = exp_minus_one_upper(x)**2/2
    assert 0 <= z < 1
    # -log(1-z) = sum z^k/k. Bound tail by geometric series.
    return sum(z**k/k for k in range(1, 6)) + z**6 / (6*(1-z))

for d,B in [(2,F(86,1000)), (3,F(3,100)), (4,F(99,10000))]:
    # Maloney, Lemmas 1-2 applied with d-1 transverse sides
    M=2**(d-1)
    x=2*B
    assert M*x < F(1,2)
    C=F(M*M,2)/(1-M*x)**2
    assert C*(1-x)>1 and C*x < F(19,20)
    print(d,'M x',float(M*x),'C x',C*x,'=',float(C*x))
    # Daugherty, Ward and Ryan, Theorem E. x upper bounds the log defect.
    a=x
    for _ in range(d-1):
        a=F(ceil((2*a+H_upper(a))*10**12),10**12)
    assert a < F(1,2)  # < log 2
    Q=H_upper(a)/x
    assert exp_minus_one_upper(x)<F(19,20)
    assert Q < {2:F(581,1000),3:F(701,1000),4:F(813,1000)}[d]
    print(d,'A upper',float(a),'Q upper',float(Q))
assert F(99,5000)<F(1,48) and F(1152,25)*F(99,5000)<F(19,20)
assert exp_minus_one_upper(F(99,5000)) < F(1,50)
# Uniformly gapped two-level example accepted by Maloney but outside Nshipyard
s=F(51,5000)
assert s/(1+s)>F(99,10000) and 2*s/(1+s)**2 < F(1,48)
print('All rational checks passed')
