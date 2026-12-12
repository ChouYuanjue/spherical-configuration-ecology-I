'''local exact cap exclusion in Gram coordinates; exact integer interval kernel.''' 
import sys,itertools as it,json
from fractions import Fraction as F
from pathlib import Path

from interval112 import I,inf,sup
E=list(it.combinations(range(7),2));N=21
A=(-1-I(14).sqrt())/6;B=-(1+2*A)/4;r=(1-A*A).sqrt();u=((I(F(7,3))-2*r*r)/4).sqrt();v=I(F(7,12)).sqrt();q=A*B+r*u
assert inf(q)>F('0.270701822747182') and sup(q)<F('0.270701822747184')
X=[[I(0),I(0),I(1)],[r,I(0),A],[-r,I(0),A]]+[[s*u,t*v,B] for s,t in it.product([-1,1],repeat=2)]
def dot(x,y):return sum((a*b for a,b in zip(x,y)),I(0))
G=[[dot(x,y) for y in X] for x in X]
act=[9,10,11,12]
rows=[];bounds=[]
for i in range(7):rows.append([I(int(i in p)) for p in E]);bounds.append(0)
for i,j in it.combinations_with_replacement(range(7),2):
 row=[]
 for a,b in E:
  row.append((G[i][a] if j==b else I(0))+(G[i][b] if j==a else I(0))+(G[b][j] if i==a else I(0))+(G[a][j] if i==b else I(0))-I(F(7,3))*int((i,j)==(a,b)))
 rows.append(row);bounds.append(6 if i==j else 5)
ids=[0,1,2,3,4,5,6,29,25,7,14,20,34,32,31,17,30,11]
J=[rows[i] for i in ids]+[[I(int(j==a)-int(j==act[0])) for j in range(N)] for a in act[1:]]
M=[row+[I(int(i==j)) for j in range(N)] for i,row in enumerate(J)]
for i in range(N):
 k=max(range(i,N),key=lambda k:abs(M[k][i].midpoint())); M[i],M[k]=M[k],M[i];p=M[i][i];assert not p.lo<=0<=p.hi;M[i]=[v/p for v in M[i]]
 for k in range(N):
  if k!=i:
   p=M[k][i];M[k]=[a-p*b for a,b in zip(M[k],M[i])]
inv=[row[N:] for row in M]
def absupper(a):return max(abs(inf(a)),abs(sup(a)))
w=[sum((inv[e][j] for e in act),I(0)) for j in range(N)]
# last three entries are exactly zero by tangent symmetry (see report).
assert all(x.lo<=0<=x.hi for x in w[18:])
Brow=[bounds[i] for i in ids];K0=sum(absupper(w[j])*Brow[j] for j in range(18))
K=max(sum(absupper(row[j])*Brow[j] for j in range(18))+K0*sum(absupper(row[j]) for j in range(18,N)) for row in inv)
print('q=',q.bound(),'K0=',float(K0),'K=',float(K),'radius lower=',1/float(K))
assert K<F("264.424") and K0<F("44.007304")
# reference W coordinates for every relabeling that preserves negative graph (case5).
threshold=F(-607,1000)
keys=set()
for p in it.permutations(range(7)):
 g=[G[p[i]][p[j]] for i,j in E]
 strong={E[k] for k,x in enumerate(g) if sup(x)<threshold}
 if strong!={(0,1),(1,2),(3,4),(5,6)}:continue
 vals=[q-x for x in g];S=1<<40
 def floor(x):return x.numerator//x.denominator
 def ceil(x):return -floor(-x)
 key=tuple((floor(inf(x)*S),ceil(sup(x)*S)) for x in vals);keys.add(key)
print('reference W relabelings',len(keys));assert len(keys)==4
Path('local7_ref.txt').write_text('\n'.join(' '.join(str(a) for ab in k for a in ab) for k in sorted(keys))+'\n')
Path('local7.json').write_text(json.dumps(dict(K0=str(K0),K=str(K),radius='1/400',ids=ids,active=act,q=q.bound(),refs=len(keys),inverse=[[x.bound() for x in row] for row in inv]),indent=2))
# Exact interval tables for the reference-centered contractor; relabel original rows via permutation.
# W_ref file contains four labelings. We instead store mapping of original edge indices to root edges.
seen={};S=1<<40
for p in it.permutations(range(7)):
 g=[G[p[i]][p[j]] for i,j in E]
 if {E[k] for k,x in enumerate(g) if sup(x)<threshold}!={(0,1),(1,2),(3,4),(5,6)}:continue
 vals=[q-x for x in g];key=tuple((floor(inf(x)*S),ceil(sup(x)*S)) for x in vals)
 seen.setdefault(key,p)
with open('local7_tables.txt','w') as f:
 for key in sorted(seen):
  p=seen[key];ip=[p.index(i) for i in range(7)];emap=[E.index(tuple(sorted((ip[i],ip[j])))) for i,j in E]
  print(*emap,file=f)
  print(*(a for ab in key for a in ab),file=f)
 # inverse J and exact w first 18 intervals. (w[18:] zero by symmetry.)
 for row in inv:print(*(z for a in row for z in (floor(inf(a)*S),ceil(sup(a)*S))),file=f)
 print(*(z for a in w[:18] for z in (floor(inf(a)*S),ceil(sup(a)*S))),file=f)
 print(*ids,file=f)
 print(*act,file=f)
