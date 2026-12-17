"""Exact stress test of the leftmost-node reduction. Python 3.10+, no dependencies."""
from fractions import Fraction as F
from itertools import combinations
from math import prod

def poly(nodes):
    c=[F(1)]
    for x in nodes:
        c=[-x*c[0]]+[c[i-1]-x*c[i] for i in range(1,len(c))]+[c[-1]]
    return c

def verify(xs,s):
    n=len(xs)-1
    rows=[]
    for i,x in enumerate(xs):
        roots=xs[:i]+xs[i+1:]
        den=prod(x-y for y in roots)
        q=[v/den for v in poly(roots)]
        l=prod(s-y for y in roots)/den
        sig=(-1)**(n-i)
        assert sig*l>0
        assert all(sig*(-1)**(n-k)*v>=0 for k,v in enumerate(q))
        rows.append((q,l,sig))
    coeffs=[[abs(a/l) for a in q] for q,l,_ in rows]
    assert all(all(a>b for a,b in zip(u[1:],v[1:])) for u,v in zip(coeffs,coeffs[1:]))
    p=[sum(sig*q[k] for q,l,sig in rows) for k in range(n+1)]
    D=sum(abs(l) for q,l,sig in rows)
    A=[(1+D)*coeffs[0][k]-abs(p[k]) for k in range(1,n+1)]
    assert all(v>0 for v in A)
    for e in [[int(k==j) for k in range(n)] for j in range(n)]+[[1]*n,list(range(1,n+1))]:
        t=1/sum(a*b for a,b in zip(e,A))
        for factor in (F(99,100),F(1),F(101,100)):
            err=[F(0)]+[t*factor*v for v in e]
            h=2*(1+sum(abs(a)*b for a,b in zip(p,err)))/(1+D)
            w=[sig*(h*l-2*sum((-1)**(n-k)*q[k]*err[k] for k in range(1,n+1))) for q,l,sig in rows]
            assert (min(w)>=0)==(factor<=1)
            if factor==1: assert w[0]==0 and min(w[1:])>0
    return 1/sum(A)
grid=[F(x,8) for x in range(7)]
count=0
for m in range(2,8):
    for xs in combinations(grid,m):
        for s in (F(7,8),F(15,16)):
            verify(xs,s)
            count+=1
print('Ordered-node instances (coefficient and sign tests only)',count)
for xs,expected in [([0,F(1,4),F(1,2)],F(1,64)),([0,F(1,8),F(3,8),F(1,2)],F(5,2872))]:
    actual=verify(xs,F(3,4))
    print('N =',len(xs)-1,'uniform radius boundary',actual)
    assert actual==expected
