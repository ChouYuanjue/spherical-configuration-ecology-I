'''Turn nonnegative rational Fourier-kernel combinations into a polynomial and
exact initial tensor Bernstein upper coefficients on the unit cube.
No grid or numerical SDP decision is used in the proof.
'''
from fractions import Fraction as F
import json,itertools as it,math,time
from pathlib import Path
import sympy as sy
P=Path(__file__).parent
def getpoly(data):
 x=sy.symbols('a b c');t=[sy.Rational(data['lo'])+(sy.Rational(data['hi'])-sy.Rational(data['lo']))*z for z in x]
 pp=lambda z:sy.Poly(z,*x,domain='QQ')
 t=list(map(pp,t));one=pp(1);zero=pp(0);out=zero
 T={}
 for i,j,k in [(0,1,2),(0,2,1),(1,2,0)]:
  a,b,c=t[i],t[j],t[k];r=c-a*b;s=(one-a*a)*(one-b*b);ls=[one,r]
  for l in range(2,9):ls.append(2*r*ls[-1]-s*ls[-2]);
  T[i,j,k]=ls
 for term in data['terms']:
  w=sy.Rational(term['w']);assert w>=0;l=term['l'];v=list(map(sy.Rational,term['v']));assert 1<=l<=8;p=[]
  for z in x:
   p.append(sum((v[k]*pp(sy.legendre(k,2*z-1)) for k in range(len(v))),zero))
  A=zero
  for i in range(3):A+=((one-t[i]*t[i])**l*p[i]*p[i])/6
  # Poly division by scalar remains Poly in exact domain, normalize if needed.
  A=pp(A)
  for i,j,k in [(0,1,2),(0,2,1),(1,2,0)]:A+=T[i,j,k][l]*p[i]*p[j]
  out+=w*A
 assert data['lo']=='-9/10' and data['hi']=='3/10'
 coeff=list(map(sy.Rational,data['identities']))
 for i,j,k in [(0,1,2),(1,2,0),(2,0,1)]:
  a,b,c=t[i],t[j],t[k]
  f=[b+c+(1+a)*sy.Rational(1,3),b*b+c*c+(a*a-sy.Rational(5,3))*sy.Rational(1,3),b*c-a*sy.Rational(1,9)]
  for group in range(3):
   out+=f[group]*sum((coeff[group*9+l]*pp(sy.legendre(l,2*x[i]-1)) for l in range(9)),zero)
 return out

def main():
 data=json.load(open(P/'design8.json'));start=time.monotonic();poly=getpoly(data);d=max(poly.degree(z) for z in poly.gens);n=d+1
 print('degrees',poly.degree_list(),'terms',len(poly.terms()),'secs',time.monotonic()-start,flush=True)
 # root Bernstein transform exact: b_i = sum_{k<=i} power_k C(i,k)/C(d,k).
 a=[F(0)]*(n**3)
 ix=lambda i,j,k:(i*n+j)*n+k
 for (i,j,k),v in poly.terms():a[ix(i,j,k)]=F(int(v.p),int(v.q))
 B=[[F(math.comb(i,k),math.comb(d,k)) if k<=i else F(0) for k in range(n)] for i in range(n)]
 for axis in range(3):
  b=[F(0)]*len(a)
  for p,q in it.product(range(n),repeat=2):
   def index(i):return ix(i,p,q) if axis==0 else (ix(p,i,q) if axis==1 else ix(p,q,i))
   line=[a[index(i)] for i in range(n)]
   for i in range(n):b[index(i)]=sum(B[i][k]*line[k] for k in range(i+1))
  a=b;print('transform axis',axis,'sec',time.monotonic()-start,flush=True)
 S=2**40;up=[-((-v.numerator*S)//v.denominator) for v in a];assert max(map(abs,up))<2**61
 print("d, bound",d,max(up))
 return d,up
import numpy as np
d,coef=main()
assert len(coef)==(d+1)**3 and max(map(abs,coef))<2**61
v=np.array(coef,dtype=np.int64).reshape(d+1,d+1,d+1)
S=2**40
B=10*S

def split(z,k):
 z=np.ascontiguousarray(np.moveaxis(z,k,0)).copy()
 a,b=np.empty_like(z),np.empty_like(z)
 a[0],b[d]=z[0],z[d]
 for j in range(1,d+1):
  n=d-j+1
  z[:n]=(z[:n]+z[1:n+1]+1)>>1
  a[j],b[d-j]=z[0],z[n-1]
 return (np.moveaxis(a,0,k),np.moveaxis(b,0,k))
count=0
stack=[(((0,S),)*3,v,0)]
maxdepth=0
upper=-2**63
while stack:
 box,z,l=stack.pop()
 count+=1
 if count%10000==0:print('Progress',count,l,flush=True)
 maxdepth=max(maxdepth,l)
 if any(box[i][0]>box[i+1][1] for i in (0,1)):continue
 T=[tuple(-9*S+12*x for x in a) for a in box]
 hi=max(a*b*c for a in T[0] for b in T[1] for c in T[2])
 if B**3+2*hi-B*sum(max(0,a,-b)**2 for a,b in T)<0:continue
 r=int(z.max())
 if r<0:
  upper=max(upper,r)
  continue

 if l>=6:
  # Affine majorant of determinant at the centre of the current box.
  # t_i=(m_i+v_i)/(2B), |v_i|<=w_i, and the quadratic error is at most sum(v_i^2)/(2B)^2.
  m0=[a+b for a,b in T];w0=[b-a for a,b in T];den=2*B
  c0=den**3+2*m0[0]*m0[1]*m0[2]+den*sum(w*w-m*m for m,w in zip(m0,w0))
  g=[2*w0[i]*(m0[i-1]*m0[i-2]-den*m0[i]) for i in range(3)]
  A0=-((-c0*S)//den**3)
  grid=[]
  for s0 in g:
   grid.append(np.array([-((-s0*S*(2*j-d))//(d*den**3)) for j in range(d+1)],dtype=np.int64))
  D=A0+grid[0][:,None,None]+grid[1][None,:,None]+grid[2][None,None,:]
  assert max(-int(D.min()),int(D.max()))<=7*S and 7*S*2**18+4095<2**61
  if int(D.max())<0:continue
  k0=D.flat[z.argmax()]
  if k0<0:
   hi0=1
   while hi0<2**18 and (-int(k0))*hi0<r*4096:hi0*=2
   if any((z+((D*mult+4095)>>12)).max()<0 for mult in (hi0,2*hi0,4*hi0,8*hi0,16*hi0) if mult<=2**18):continue
 k=l%3
 a,b=box[k]
 if (a+b)%2 or a==b:print(box,[(j[0]/B,j[1]/B) for j in T]);raise ArithmeticError()
 m=(a+b)//2
 for iv,u in zip(((a,m),(m,b)),split(z,k)):
  stack.append((box[:k]+(iv,)+box[k+1:],u,l+1))
print('PASS',count,maxdepth,upper,'/',S)
