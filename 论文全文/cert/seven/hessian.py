'''Full nine-dimensional stable PBP Hessian: exact interval pivots.'''
from series import I,J,setup,evaljet,solve
import json
from pathlib import Path
P=Path(__file__).parent
X,B0=setup('mirror');_,B1=setup('halfturn');cs=[x[0] for x in X[:5]];ss=[x[1] for x in X[:5]]
B=[B0[0],B1[0],B0[1],B0[2],B1[1],B0[3],B0[4]]
for freq in [1,2]:
 V=[[I(0)]*3 for _ in range(7)]
 for i in range(5):V[i]=[-cs[(freq*i)%5]*ss[i],cs[(freq*i)%5]*cs[i],I(0)]
 B.append(V)
B.append(B0[-1]);V=[[I(0)]*3 for _ in range(7)];V[5][1]=V[6][1]=I(1);B.append(V)
# 11 coordinates: two soft, nine stable. evaljet excludes dummy first.
assert len(B)==11
# verify span by Euclidean Gram (stable and soft)
M=[[sum((a*b for va,vb in zip(v,w) for a,b in zip(va,vb)),I(0)) for w in B] for v in B]
_,basis=solve(M,[I(0)]*11)
for v in B:
 for i,x in enumerate(X):z=sum((a*b for a,b in zip(x,v[i])),I(0));assert z.lo<=0<=z.hi
 for k in range(3):l,m=(k+1)%3,(k+2)%3;z=sum((x[l]*u[m]-x[m]*u[l] for x,u in zip(X,v)),I(0));assert z.lo<=0<=z.hi
D=[[I(0)]*3 for _ in X];B=[D]+B;out=[]
for pot in ['inv','log']:
 J.n=1;H=[]
 for j in range(11):
  G=evaljet(X,B,[J(0)]+[J([0,int(i==j)]) for i in range(11)],pot);H.append([g[1] for g in G]);assert all(g[0].lo<=0<=g[0].hi for g in G)
 H=list(map(list,zip(*H)));A=[r[2:] for r in H[2:]];_,piv=solve(A,[I(0)]*9)
 assert all(H[i][j].lo<=0<=H[i][j].hi for i in range(2) for j in range(11))
 print(pot,'stable pivots',[float(__import__('fractions').Fraction(x[0])) for x in piv]);out.append(dict(potential=pot,pivots=piv,H=[[x.bound() for x in r] for r in H]))
(P/'hessian.json').write_text(json.dumps(dict(basis=basis,results=out),indent=2))
# Coulomb derivative and Hessian in the same transverse slice.
def dot(x,y):return sum((a*b for a,b in zip(x,y)),I(0))
def second(U,V):
 z=I(0)
 for i in range(7):
  for j in range(i):
   d=2-2*dot(X[i],X[j])
   du=2*(dot(X[i],U[j])+dot(X[j],U[i]))
   dv=2*(dot(X[i],V[j])+dot(X[j],V[i]))
   dt=4*(dot(U[i],V[j])+dot(U[j],V[i])-dot(X[i],X[j])*(dot(U[i],V[i])+dot(U[j],V[j])))
   z+=(dt+3*du*dv/d)/(d*d.sqrt())
 return z
C=[[second(U,V) for V in B[1:]] for U in B[1:]]
_,cp=solve(C,[I(0)]*11)
print('Coulomb pivots',[float(__import__('fractions').Fraction(x[0])) for x in cp])
