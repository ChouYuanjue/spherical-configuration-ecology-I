'''Rigorous PBP reduced Taylor coefficients, using 112-bit integer intervals.
No floating point in coefficient construction, elimination, or sign checks.
Tangent chart x=((1-|u|²)x0+2u)/(1+|u|²), linear rotation slice.
Stable implicit jets to order 5 suffice to compute minimized energy through order 10.
'''
from interval112 import I, S, inf,sup
from fractions import Fraction as F
import json,sys
from pathlib import Path
P=Path(__file__).parent
class J:
 n=1
 def __init__(self,x=0):
  if isinstance(x,J): self.a=x.a[:]
  elif isinstance(x,list): self.a=[I(v) for v in x]+[I(0)]*(self.n+1-len(x))
  else:self.a=[I(x)]+[I(0)]*self.n
 def __add__(a,b):
  b=J(b);return J([x+y for x,y in zip(a.a,b.a)])
 __radd__=__add__
 def __neg__(a):return J([-x for x in a.a])
 def __sub__(a,b):return a+-J(b)
 def __rsub__(a,b):return J(b)+-a
 def __mul__(a,b):
  b=J(b);return J([sum((a.a[i]*b.a[k-i] for i in range(k+1)),I(0)) for k in range(J.n+1)])
 __rmul__=__mul__
 def inv(a):
  b=[a.a[0].inv()]
  for k in range(1,J.n+1):b.append(-sum((a.a[i]*b[k-i] for i in range(1,k+1)),I(0))/a.a[0])
  return J(b)
 def __truediv__(a,b):return a*J(b).inv()
 def __rtruediv__(a,b):return J(b)*a.inv()
 def deriv(a):return J([a.a[k]*k for k in range(1,J.n+1)])
def dot(a,b):return sum((x*y for x,y in zip(a,b)),J(0))
def setup(kind):
 r5=I(5).sqrt();c=(r5-1)/4;s=((5+r5)/8).sqrt();c2=-(r5+1)/4;s2=((5-r5)/8).sqrt()
 cs=[I(1),c,c2,c2,c];ss=[I(0),s,s2,-s2,-s]
 X=[[cs[i],ss[i],I(0)] for i in range(5)]+[[I(0),I(0),I(1)],[I(0),I(0),I(-1)]]
 B=[]
 # variables: soft, stable vertical constant (mirror only), stable vertical k,
 # stable azimuth sin(theta), stable azimuth sin(2theta), pole common x
 for name in (['soft','const','k','p','q','a'] if kind=='mirror' else ['soft','k','p','q','a']):
  V=[[I(0) for j in range(3)] for i in range(7)]
  for i in range(5):
   if name=='soft':V[i][2]=cs[(2*i)%5] if kind=='mirror' else ss[(2*i)%5]
   if name=='const':V[i][2]=I(1)
   if name=='k':V[i][2]=cs[i] if kind=='mirror' else ss[i]
   if name in ['p','q']:
    a=ss[i] if name=='p' else ss[(2*i)%5];V[i][0]=-a*ss[i];V[i][1]=a*cs[i]
  if name=='k':
   ix=0 if kind=='mirror' else 1;V[5][ix]=I(F(5,4));V[6][ix]=I(F(-5,4))
  if name=='a':V[5][0]=V[6][0]=I(1)
  B.append(V)
 return X,B

def evaljet(X,B,w,kind,grad=True):
 n=len(B);U=[[sum((w[k]*B[k][i][j] for k in range(n)),J(0)) for j in range(3)] for i in range(7)]
 norm=[dot(u,u) for u in U];den=[(1+a).inv() for a in norm];Y=[[((1-norm[i])*X[i][j]+2*U[i][j])*den[i] for j in range(3)] for i in range(7)]
 if grad:
  forces=[[J(0) for _ in range(3)] for _ in range(7)]
 else: E=J(0)
 for i in range(7):
  for j in range(i):
   t=dot(Y[i],Y[j]); inv=(1-t).inv()
   if grad:
    g=inv if kind=='log' else inv*inv
    for h in range(3):forces[i][h]=forces[i][h]+g*Y[j][h];forces[j][h]=forces[j][h]+g*Y[i][h]
   elif kind=='inv': E=E+inv
   else:
    # constant immaterial; coefficients of -log(1-t) via derivative
    de=t.deriv()*inv;E=E+J([I(0)]+[de.a[k-1]/k for k in range(1,J.n+1)])
 if not grad:return E.a
 ans=[]
 for V in B[1:]:
  val=J(0)
  for i in range(7):
   uv=dot(U[i],[J(x) for x in V[i]])
   d=[2*(J(V[i][j])-uv*(J(X[i][j])+Y[i][j]))*den[i] for j in range(3)]
   val=val+dot(forces[i],d)
  ans.append(val.a)
 return ans

def solve(A,b):
 A=[list(row)+[z] for row,z in zip(A,b)];n=len(A);piv=[]
 for i in range(n):
  p=A[i][i]; assert p.lo>0,('nonpositive pivot',p.bound());piv.append(p.bound())
  for j in range(i+1,n):
   c=A[j][i]/p
   for k in range(i+1,n+1):A[j][k]=A[j][k]-c*A[i][k]
   A[j][i]=I(0)
 x=[I(0) for _ in range(n)]
 for i in reversed(range(n)):x[i]=(A[i][n]-sum((A[i][j]*x[j] for j in range(i+1,n)),I(0)))/A[i][i]
 return x,piv

def verify(kind,pot):
 X,B=setup(kind);m=len(B)-1; J.n=1
 H=[]
 for j in range(m):
  w=[J([0,int(k==j+1)]) for k in range(m+1)];G=evaljet(X,B,w,pot);H.append([g[1] for g in G]);assert all(g[0].lo<=0<=g[0].hi for g in G)
 H=list(map(list,zip(*H)));G=evaljet(X,B,[J([0,1])]+[J(0)]*m,pot);assert all(g[1].lo<=0<=g[1].hi for g in G)
 W=[[I(0)]*6 for _ in range(m+1)];W[0][1]=I(1);allpiv=None
 for k in range(2,6):
  J.n=k;g=evaljet(X,B,[J(w[:k+1]) for w in W],pot);c,piv=solve(H,[-z[k] for z in g]);allpiv=piv
  for j in range(m):W[j+1][k]=c[j]
  print(pot,kind,'order',k,[round(z.midpoint(),10) for z in c],flush=True)
 J.n=10;E=evaljet(X,B,[J(w) for w in W],pot,False)
 # independently verify stable gradient through degree 5
 J.n=5;g=evaljet(X,B,[J(w) for w in W],pot);assert all(v.lo<=0<=v.hi for row in g for v in row)
 print(pot,kind,'coefficients',[(k,E[k].midpoint(),float(sup(E[k])-inf(E[k]))) for k in range(2,11,2)],flush=True)
 return dict(kind=kind,potential=pot,H=[[z.bound() for z in row] for row in H],pivots=allpiv,W=[[z.bound() for z in w] for w in W],E=[z.bound() for z in E]),E
if __name__=='__main__':
 out=[]
 for pot in ['inv','log']:
  a,E=verify('mirror',pot);b,F0=verify('halfturn',pot);d=E[10]-F0[10]
  assert all((E[k]-F0[k]).lo<=0<=(E[k]-F0[k]).hi for k in range(1,10))
  assert (45966 if pot=='inv' else 12345)<inf(d)<sup(d)<(45967 if pot=='inv' else 12346)
  print('DIFFERENCE',pot,d.midpoint(),d.bound(),flush=True);out.append(dict(potential=pot,mirror=a,halfturn=b,difference=d.bound(),sign='positive' if d.lo>0 else 'negative' if d.hi<0 else 'unknown'))
 (P/'series.json').write_text(json.dumps(out,indent=2))
