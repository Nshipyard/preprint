"""Exact synthetic controls. Run with the directory of the EdgeScope distribution."""
from fractions import Fraction as F
import sys, json, subprocess, hashlib, tempfile
from pathlib import Path
E=Path(sys.argv[1])
tool=E/'dist/edgescope.pyz'
assert hashlib.sha256(tool.read_bytes()).hexdigest()=='aabb283fd7427b780bf41c62b4db85732339341879fa2ced293ca05e56045376'
def edge(seq,cut):
 d=json.loads((E/'examples/moments.json').read_text())
 row=d['prefix'][0]
 d['cut']=str(cut)
 d['context']['source']=row['context']['source']='rational spectral control'
 row['evidence']='direct summation of synthetic moments'
 row['C']=[[str(x)]*2 for x in seq]
 with tempfile.TemporaryDirectory() as tmp:
  p=Path(tmp)/'data.json'
  p.write_text(json.dumps(d))
  return json.loads(subprocess.check_output([sys.executable,str(tool),'moments',str(p)]))['result']['verdict']
def moment(law,k):
 return sum(p*x**k for x,p in law.items())
def probe(i,test,msg):
 if not test: raise ArithmeticError(i)
 print(f'{i:02} PASS {msg}')
r=F(1,2);s=F(3,4)
u=F(1,10**12)
probe(1,all(0<=u*(F(1,k+1)-F(1,4)**k)<=u for k in range(100)),'uniform tail below tolerance')
# Uniform [0,1] tail matches its two moments using three interior nodes
from math import prod
def cardinal(nodes,i,x):
 return prod((x-y)/(nodes[i]-y) for j,y in enumerate(nodes) if j!=i)
nodes=[F(i,8) for i in (1,2,3)]
# integrate quadratics by Simpson
w=[sum(a*cardinal(nodes,i,x) for a,x in [(1,F(0)),(4,r),(1,F(1))])/6 for i in range(3)]
b=[F(1,3)-F(1,100)*v for v in w]
probe(2,min(b)>0 and all(sum(v*x**k for v,x in zip(b,nodes))+F(1,100*(k+1))==sum(x**k for x in nodes)/3 for k in range(3)),f'exact gapless match {list(map(str,b))} plus 1/100 uniform')
v=edge([F(1,4)**k for k in range(10)],r)
probe(3,'VIOLATED' not in v,'pure exponential '+v)


probe(4,all((r+u)**k-r**k<=k*u for k in range(1,50)),'collapsing margin')
law={F(1,4):1-u,r+u:u/2,F(7,8):u/2}
probe(5,all(moment(law,k)-sum(p*min(x,r)**k for x,p in law.items())<=k*u+u/2 for k in range(25)),'clip cost bounded')
probe(6,F(1,10)*s**6>r**6 and F(1,10)*s**5<r**5,'monomial crosses at 6')

def T(k,x):
 a,b=F(1),x
 for _ in range(k):a,b=b,2*x*b-a
 return a
nodes=[F(0),F(1,8),F(3,8),r]
eta=2/(1+T(3,2*s/r-1))
probe(7,eta==F(2,27)<F(1,10) and 2/(1+T(2,2*s/r-1))>F(1,10),'threshold '+str(eta))
def split(w):
 return ({x:v for x,v in zip(nodes,w) if v>0},{x:-v for x,v in zip(nodes,w) if v<0})
w=[eta*cardinal(nodes,i,s) for i in range(4)]
a,b=split(w);b[s]=eta
probe(8,sum(a.values())==1 and all(moment(a,k)==moment(b,k) for k in range(4)),f'exact pair weights {list(map(str,w))}')
def avg(f):
 return (f(s)+4*f((1+s)/2)+f(F(1)))/6
w2=[F(1,4)*eta*avg(lambda x:cardinal(nodes,i,x)) for i in range(4)]
a,b=split(w2)
probe(9,sum(a.values())<1 and all(moment(a,k)==moment(b,k)+eta/4*avg(lambda x:x**k) for k in range(4)),'continuous tail 1/54 with common padding '+str(1-sum(a.values())))

P=lambda x:T(3,4*x-1)
cost=abs(P(-1)-P(0))
probe(10,cost==484,'cubic coefficient cost 484')
def noisy(e):
 h=(2+2*e*cost)/27
 z=[h*cardinal(nodes,i,s)+2*e*(cardinal(nodes,i,F(-1))-cardinal(nodes,i,F(0))) for i in range(4)]
 return h,z
e=F(1,10000)
h,z=noisy(e);a,b=split(z);b[s]=h
probe(11,sum(a.values())==sum(b.values())==1 and all(moment(b,k)-moment(a,k)==2*e*(-1)**(3-k) for k in (1,2,3)),'noisy threshold '+str(h))
h,z=noisy(F(1,50))
probe(12,h<1 and any(z[i]*(-1)**(3-i)<0 for i in range(4)),'large-error sign failure')

def ratio(c,t):
 return c(t)**2*c(4*t)/c(2*t)**3
power=lambda t:F(1,t**5)
probe(13,all(ratio(power,t)==ratio(lambda k:power(k)*r**k,t)==32 for t in (1,2,4,8)),'curvature invariant under energy translation')
bad=edge([s**k for k in range(10)],r)
probe(14,'VIOLATED' in bad,'outer atom '+bad)
mix=lambda k:(1-u)*r**k+u*F(1,k+1)
probe(15,mix(1)<F(51,100) and mix(65)/mix(64)>F(98,100),'late ratio exceeds 0.98 despite first ratio 0.5')
