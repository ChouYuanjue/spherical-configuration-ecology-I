"""Necessary linear equalities for a specified sharp three-point certificate.
Only exact field arithmetic. PSD and polynomial positivity are NOT solved.
"""
from face42 import K,Q,R,triangles,q
from sympy.polys.matrices import DomainMatrix
import sympy as s,json
from pathlib import Path
class J:
 def __init__(self,v,d=None):
  self.v=v if isinstance(v,type(K.one)) else Q(v)
  self.d=d if d is not None else [K.zero]*3
 def __add__(a,b):
  if not isinstance(b,J):b=J(b)
  return J(a.v+b.v,[x+y for x,y in zip(a.d,b.d)])
 __radd__=__add__
 def __neg__(a):return J(-a.v,[-x for x in a.d])
 def __sub__(a,b):return a+-b if isinstance(b,J) else a+-J(b)
 def __rsub__(a,b):return -a+b
 def __mul__(a,b):
  if not isinstance(b,J):b=J(b)
  return J(a.v*b.v,[a.v*y+b.v*x for x,y in zip(a.d,b.d)])
 __rmul__=__mul__
 def __pow__(a,n):
  if n==0:return J(1)
  return J(a.v**n,[n*a.v**(n-1)*x for x in a.d])
 def __truediv__(a,n):return a*J(K.one/Q(n))

def poly(p,t):
 a=J(0)
 for v in reversed(p):a=a*t+J(v)
 return a

def ker(k,p,r,a,b,c,tk):
 # diagonal, sum over edges; cross, sum over pivots
 out=sum(((1-t*t)**k*poly(p,t)*poly(r,t)/6 for t in (a,b,c)),J(0))
 for i,(u,v) in enumerate(((a,b),(a,c),(b,c))):
  out+=(poly(p,u)*poly(r,v)+poly(p,v)*poly(r,u))*tk[i][k]/2
 return out

def recurrence(a,b,c,d):
 t=[J(1),c-a*b]
 for k in range(2,d+1):t.append(2*(c-a*b)*t[-1]-(1-a*a)*(1-b*b)*t[-2])
 return t

def linear_identity(j,a,b,c):
 return sum((u**j*v+v**j*u for u,v in ((a,b),(a,c),(b,c))),J(0))+sum(((1+t)*t**j for t in (a,b,c)),J(0))/3

rows=[]
for d in (2,3,4,5,6,8):
 kernels=[]
 for k in range(d+1):
  n=d-k+1; basis=[[Q(v) for v in vec] for vec in R[k][:n,:n].nullspace()]
  for i,p in enumerate(basis):
   for j in range(i,len(basis)):kernels.append((k,p,basis[j],1 if i==j else 2))
 matrix=[];rhs=[];values=derivs=0
 for tri in triangles:
  a,b,c=[J(v,[K.one if i==j else K.zero for j in range(3)]) for i,v in enumerate(tri)]
  tk=[recurrence(a,b,c,d),recurrence(a,c,b,d),recurrence(b,c,a,d)]
  cols=[ker(k,p,r,a,b,c,tk)*n for k,p,r,n in kernels]+[linear_identity(j,a,b,c) for j in range(2*d+1)]
  en=(a*a+b*b+c*c)/6-J(s.Rational(16787,2500*56))
  matrix.append([v.v for v in cols]);rhs.append(en.v);values+=1
  det=1+2*a*b*c-a*a-b*b-c*c
  if K.to_sympy(det.v).is_positive is True:
   for i,t in enumerate(tri):
    if t!=q:
     matrix.append([v.d[i] for v in cols]);rhs.append(en.d[i]);derivs+=1
 dm=DomainMatrix(matrix,(len(matrix),len(matrix[0])),K)
 dm1=DomainMatrix([row+[v] for row,v in zip(matrix,rhs)],(len(matrix),len(matrix[0])+1),K)
 rank=dm.rank();aug=dm1.rank()
 result=dict(d=d,kernel_variables=len(kernels),center_variables=2*d+1,equalities=values+derivs,value_equalities=values,derivative_equalities=derivs,rank=rank,augmented_rank=aug,linear_consistent=rank==aug)
 rows.append(result);print(result,flush=True)
Path(__file__).with_suffix('.json').write_text(json.dumps(rows,indent=2))
