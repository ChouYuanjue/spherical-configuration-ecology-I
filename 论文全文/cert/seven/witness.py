'''Exact witness, constants and saved-run coverage audit. Does not pretend to replay C++ leaf proofs.'''
from interval112 import *
import json,itertools,re
from pathlib import Path
P=Path(__file__).resolve().parent
w=json.load(open(P/'points.json'));X=[[F(t) for t in x] for x in w['X']];dot=lambda a,b:sum(x*y for x,y in zip(a,b));assert all(dot(x,x)==1 for x in X)
t=[dot(a,b) for a,b in itertools.combinations(X,2)];q=F(111,500);T=F('39.59590');H=10**8
assert max(t)<q and max(t)==F(w['max_t']);E=2*sum(exp(I(a/2)) for a in t);assert sup(E)<F("39.595887730953") and sup(E)+F(21,H)<T
assert F(100**10,math.factorial(10)*H)>T
# Taylor error p9 upper < 1e-9 uniformly, cos truncated at degree20 remainder <2^-54.
assert 2*F(5,3)*F(1,2)**10/math.factorial(10)<F(1,10**9)
assert (F(1570796326794897,10**15))**22/math.factorial(22)<F(1,2**54)
# Exact Legendre coefficients, proved via integration of polynomial terms using Rodrigues expansion.
# coefficient of x^m in P_l(x), m=l-2j
A=[]
for l in range(10):
 a=F(0)
 for j in range(l//2+1):
  m=l-2*j;c=(-1)**j*F(math.factorial(2*l-2*j),2**l*math.factorial(j)*math.factorial(l-j)*math.factorial(m))
  for k in range(10):
   if (m+k)%2==0:a+=F(2,2**k*math.factorial(k))*c*F(2,m+k+1)*F(2*l+1,2)
 A.append(a)
assert all(a>0 for a in A);assert A[1]==F(349215329,340623360) and A[2]==F(2167177,12773376)
L=F(49,2)*A[0]-F(7,2)*sum(A);assert F(float(39.52629104425877))<L
for name,roots in [('halfturn.log',1),('mirror2.log',2),('mirror3.log',1)]:
 line=(P/name).read_text();d={k:int(v) for k,v in re.findall(r'(\w+) (\d+)(?:\s|$)',line)};assert d['frontier']==0 and d['visited']==2*d['split']+roots
 if 'order' in d:assert d['visited']==d['split']+d['order']+d['planar']+d['energy']
 else:assert d['visited']==d['split']+sum(d[k] for k in ['moments','cap','direct','tangent'])
 print(name,'coverage count consistent',d['visited'])
r=json.load(open(P/'triangles.json'));assert r['remaining']==0 and r['visited']==2*len(r['leaves'])-1
paths=[x[0] for x in r['leaves']];assert len(set(paths))==len(paths) and sum(F(1,2**len(x)) for x in paths)==1 and all(not x.startswith(y) for x in paths for y in paths if x!=y)
print('exact witness max',float(max(t)),'soft upper',float(sup(E)),'total upper',float(sup(E)+F(21,H)),'target',float(T),'Legendre baseline',L)
