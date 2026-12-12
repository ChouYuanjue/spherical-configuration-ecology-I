"""Exact sharp three-point kernel face for the hard-cap D2d target.
No SDP or numerical optimization. Arithmetic in Q(sqrt(1729)).
"""
import sympy as s
from itertools import combinations
from collections import Counter
from pathlib import Path
import json
K=s.QQ.algebraic_field(s.sqrt(1729)); Q=lambda a:K.convert(a)
q=Q(s.Rational(3,10)); A=Q((73+s.sqrt(1729))/200); B=Q((73-s.sqrt(1729))/200)
# upper A on x, upper B on y, lower A on y, lower B on x
pts=[(h,a,axis,sgn) for h,a,axis in [(1,A,0),(1,B,1),(-1,A,1),(-1,B,0)] for sgn in (1,-1)]
def dot(p,r):
 h,a,i,e=p; H,b,j,f=r
 return h*H*(a if a==b else q)+(e*f*(1-a if a==b else 2*q) if i==j else K.zero)
G=[[dot(p,r) for r in pts] for p in pts]
assert all(sum(row,K.zero)==K.zero for row in G)
assert sum((G[i][j]**2 for i,j in combinations(range(8),2)),K.zero)==Q(s.Rational(16787,2500))
T=Counter((G[i][j],G[i][l],G[j][l]) for i in range(8) for j in range(8) if j!=i for l in range(8) if l!=i)
# the actual unordered triangles, modulo vertex permutations of each triangle
triangles=Counter(tuple(sorted([G[i][j],G[i][l],G[j][l]],key=lambda x:float(K.to_sympy(x)))) for i,j,l in combinations(range(8),3))
# numeric sort is only for grouping; equality/rank calculations exact. Prove order of the six levels using exact sign.
levels=sorted(set(G[i][j] for i,j in combinations(range(8),2)),key=lambda x:float(K.to_sympy(x)))
assert len(levels)==6 and all((K.to_sympy(b-a)).is_positive is True for a,b in zip(levels,levels[1:]))
assert levels[-1]==q
MAX=8
M={k:[[K.zero for j in range(MAX-k+1)] for i in range(MAX-k+1)] for k in range(MAX+1)}
for (a,b,c),n in T.items():
 t=[K.one,c-a*b]
 for k in range(2,MAX+1):t.append(2*(c-a*b)*t[-1]-(1-a*a)*(1-b*b)*t[-2])
 ap=[a**j for j in range(MAX+1)]; bp=[b**j for j in range(MAX+1)]
 for k in range(MAX+1):
  for i in range(MAX-k+1):
   for j in range(MAX-k+1):M[k][i][j]+=n*t[k]*ap[i]*bp[j]
# Exact moment entries rational: A/B conjugation is a relabeling.
R={k:s.Matrix([[K.to_sympy(v) for v in row] for row in m]) for k,m in M.items()}
assert all(v.is_Rational for m in R.values() for v in m)
rows=[]; bases={}
for d in (2,3,4,5,6,8):
 ranks=[]; dims=[]
 for k in range(d+1):
  n=d-k+1; m=R[k][:n,:n]; basis=m.nullspace(); rank=n-len(basis)
  assert all(m*v==s.zeros(n,1) for v in basis)
  ranks.append(rank);dims.append(len(basis));bases[f'{d},{k}']=[[str(v) for v in b] for b in basis]
 before=sum(n*(n+1)//2 for n in range(1,d+2)); after=sum(n*(n+1)//2 for n in dims)
 rows.append(dict(d=d,ranks=ranks,nullities=dims,before=before,after=after)); print(rows[-1],flush=True)
print('triangle types',len(triangles),'ordered anchor triple types',len(T),flush=True)
Path(__file__).with_suffix('.json').write_text(json.dumps(dict(rows=rows,triangles=[{'levels':[str(K.to_sympy(x)) for x in t],'count':n} for t,n in triangles.items()],bases=bases),indent=2))
