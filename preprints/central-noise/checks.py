from fractions import Fraction as Q
from itertools import product
from math import comb,sqrt,exp,cos,sin,pi
from scipy.special import ive
from scipy.integrate import quad
def moment(n):
 return Q(0) if n%2 else Q(comb(n,n//2),(1+n//2)*2**n)
p={1:Q(15,8),3:Q(-10,8),5:Q(3,8)}
v=sum(x*y*moment(i+j) for i,x in p.items() for j,y in p.items())
c=sum(x*moment(i+1) for i,x in p.items())
assert v==Q(15709,32768) and c==Q(175,512)
t=sqrt(2)-1
alpha=sqrt(t/float(v))
assert 0<alpha<1
print('moments',v,c,'alpha',alpha)
# Finite exact sign sums on a 3 by 3 square. Independent polynomial integrations at each bond.
sites=list(product(range(3),repeat=2))
edges=[(i,j) for i,x in enumerate(sites) for j,y in enumerate(sites) if sum(abs(a-b) for a,b in zip(x,y))==1 and i<j]
e1=edges.index((0,1));e2=edges.index((7,8))
for a in (0.,.3,alpha):
 z=w=spin=0
 for s in product([1,-1],repeat=9):
  z0=y=1
  for k,(i,j) in enumerate(edges):
   b=1+a*a*float(v)*s[i]*s[j]
   z0*=b
   y*=a*float(c)*(s[i]+s[j]) if k in (e1,e2) else b
  z+=z0; w+=y; spin+=z0*(s[0]+s[1])*(s[7]+s[8])
 assert abs(w/z-(a*float(c)/(1+a*a*float(v)))**2*spin/z)<1e-12
 print('finite graph',a,'covariance',w/z)
for k in [.05,.5,1,4,10]:
 f=lambda x:sin(x)**2*exp(k*(cos(x)-1))
 r=quad(lambda x:f(x)*cos(x),0,pi)[0]/quad(f,0,pi)[0]
 assert abs(r-ive(2,k)/ive(1,k))<1e-12
 print('kappa',k,'two-plaquette multiplier',r**8)
