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
  for l in range(2,7):ls.append(2*r*ls[-1]-s*ls[-2]);
  T[i,j,k]=ls
 for term in data['terms']:
  w=sy.Rational(term['w']);assert w>=0;l=term['l'];v=list(map(sy.Rational,term['v']));c0=v[0] if l==0 else sy.Rational(0);v=v[int(l==0):];p=[]
  for z in x:
   p.append(sum((v[k]*pp(sy.legendre(k,2*z-1)) for k in range(len(v))),zero))
  A=pp(c0*c0/10)
  for i in range(3):A+=((one-t[i]*t[i])**l*p[i]*p[i]+2*c0*p[i])/5
  # Poly division by scalar remains Poly in exact domain, normalize if needed.
  A=pp(A)
  for i,j,k in [(0,1,2),(0,2,1),(1,2,0)]:A+=T[i,j,k][l]*p[i]*p[j]
  out+=w*A
 return out

def main():
 data=json.load(open(P/'three_coeff33.json'));start=time.monotonic();poly=getpoly(data);d=max(poly.degree(z) for z in poly.gens);n=d+1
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
 root=str(d)+'\n'+' '.join(map(str,up))+'\n'
 if (P/'three_bern33.txt').exists():
  assert (P/'three_bern33.txt').read_text()==root
  print('Exact root coefficient replay passed')
 else:(P/'three_bern33.txt').write_text(root)
 print('Bernstein root range',float(min(a)),float(max(a)),'sec',time.monotonic()-start,flush=True)
if __name__=='__main__':

 main()
