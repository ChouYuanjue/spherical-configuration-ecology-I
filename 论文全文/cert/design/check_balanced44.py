"""Exact finite consistency checks for the balanced four-block theorem.
The theorem itself is analytic (see report), not a numerical optimization.
"""
from itertools import product, permutations
from fractions import Fraction as F
import sympy as sp
from pathlib import Path
import json
H=sp.Matrix([[1,1,1],[1,-1,-1],[-1,1,-1],[-1,-1,1]])
assert H.T*H==4*sp.eye(3)
assert H*H.T==4*sp.eye(4)-sp.ones(4)
mat=[]
for perm in permutations(range(4)):
 P=sp.zeros(4)
 for i,j in enumerate(perm):P[i,j]=1
 T=H.T*P*H/4
 assert T*T.T==sp.eye(3)
 assert all(sum(abs(T[i,j]) for j in range(3))==1 for i in range(3))
 assert sp.prod(sum(T[i,j] for j in range(3)) for i in range(3))==1
 mat.append(T)
for A,B in product(mat,repeat=2):
 d=[sum((A[i,j]-B[i,j])**2 for j in range(3)) for i in range(3)]
 assert all(d[k]<=sum(d)-d[k] for k in range(3))
for a,b in product(list(H.tolist()),repeat=2):
 z=[a[i]*b[i] for i in range(3)]
 for k in range(3):
  i,j=[v for v in range(3) if v!=k]
  assert z[i]+z[j]-z[k]==1-4*int(z[i]==z[j]==-1)
q,x,y,z=sp.symbols('q x y z',real=True)
S=[x,y,2-x-y]; k=4*q*q
b=[v*v-k for v in S]
H2=2*sum(b[i]*b[j] for i,j in [(0,1),(1,2),(2,0)])-sum(v*v for v in b)
R2=sum((v-sp.Rational(2,3))**2 for v in S); skew=sp.prod(v-sp.Rational(2,3) for v in S)
expr=sp.Rational(16,27)-sp.Rational(8,3)*k+3*k*k-(sp.Rational(8,3)+2*k)*R2-16*skew
assert sp.expand(H2-expr)==0
s=1-3*q*q
assert sp.factor(H2.subs({x:1-s/2,y:1-s/2}))==0
assert sp.factor((s*s-k)-4*((1-s/2)**2-k))==0
qq=F(3,10); delta=F(1,3)-3*qq**2
assert F(20,3)+12*delta**2==F(16787,2500)
out={'Hadamard_vertex_permutations':len(mat),'row_distance_triangle_checks':len(mat)**2*3,'binary_sign_checks':48,'Heron_identity':'EXACT','Heron_equality_family':'EXACT','Mstar_q03':str(F(16787,2500))}
Path(__file__).with_name('check_balanced44.json').write_text(json.dumps(out,indent=2));print(out)
