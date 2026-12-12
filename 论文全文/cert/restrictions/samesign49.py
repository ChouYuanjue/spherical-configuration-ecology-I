"""Exact same-sign face exclusion. Only Python standard library.
Outward integer interval arithmetic; finite cover of b=0, 3 variables.
"""
from fractions import Fraction as Q
from math import comb, isqrt
from pathlib import Path
import json,time
S=1<<60
class I:
 __slots__=('lo','hi')
 def __init__(self,lo,hi=None,raw=False):
  if raw:self.lo,self.hi=lo,hi;return
  lo=Q(lo);hi=lo if hi is None else Q(hi)
  self.lo=lo.numerator*S//lo.denominator;self.hi=-((-hi.numerator*S)//hi.denominator)
 def __add__(self,b):
  if not isinstance(b,I):b=I(b)
  return I(self.lo+b.lo,self.hi+b.hi,True)
 __radd__=__add__
 def __neg__(self):return I(-self.hi,-self.lo,True)
 def __sub__(self,b):return self+-b if isinstance(b,I) else self+(-b)
 def __rsub__(self,b):return -self+b
 def __mul__(self,b):
  if isinstance(b,int):return I(min(self.lo*b,self.hi*b),max(self.lo*b,self.hi*b),True)
  if not isinstance(b,I):b=I(b)
  v=[self.lo*b.lo,self.lo*b.hi,self.hi*b.lo,self.hi*b.hi];return I(min(v)//S,-((-max(v))//S),True)
 __rmul__=__mul__
 def sq(self):return I(0 if self.lo<=0<=self.hi else min(self.lo*self.lo,self.hi*self.hi)//S,-((-max(self.lo*self.lo,self.hi*self.hi))//S),True)
 def sqrt(self):
  assert self.lo>=0
  lo=isqrt(self.lo*S);hi=isqrt(self.hi*S);return I(lo,hi+(hi*hi<self.hi*S),True)
 def pow(self,n):
  if n==0:return I(1)
  if n==1:return self
  assert self.lo>=0
  d=S**(n-1);return I(self.lo**n//d,-((-self.hi**n)//d),True)
 def midpoint(self):return I((self.lo+self.hi)//2,(self.lo+self.hi)//2,True)
 def split(self):
  m=(self.lo+self.hi)//2;return I(self.lo,m,True),I(m,self.hi,True)
 def __repr__(self):return str((self.lo/S,self.hi/S))

ks=range(4,13)
root2=I(2).sqrt();ref={k:8*I(Q(4,3)).pow(k)+4*I(Q(2,3)).pow(k)+8*((2+root2)*Q(1,3)).pow(k)+8*((2-root2)*Q(1,3)).pow(k) for k in ks}
q=I(Q(121,200));zero=I(0)
def shells(a,c,d):
 # b=0. two own antipodal points contribute 0^k; 8 cross terms are 1^k.
 # Use even binomial representation for paired planar terms.
 A=a.sq();C=c.sq();D=d.sq();cd=c*d
 R2=(1-C)*(1-D)
 return A,C,D,cd,R2

def feasible(a,c,d):
 if c.hi<d.lo or c.lo+d.lo>0:return False
 if (a*c).lo>q.hi or (a*d).lo>q.hi:return False
 A,C,D,cd,R2=shells(a,c,d)
 if (cd+R2.sqrt()).lo>q.hi:return False
 return True

def moment(A,C,D,cd,R2,ac,ad,k):
 # (1+x)^k+(1-x)^k = 2 sum even binomial coefficients
 # plane a,b=0; plane c,d
 out=8+(2*A).pow(k)+(2*C).pow(k)+(2*D).pow(k)
 out+=4*sum((comb(k,2*j)*(1-A).pow(j) for j in range(k//2+1)),I(0))
 out+=4*sum((comb(k,2*j)*(1+cd).pow(k-2*j)*R2.pow(j) for j in range(k//2+1)),I(0))
 out+=4*((1+ac).pow(k)+(1+ad).pow(k))
 return out

def check_constants():
 assert Q(796,1000)**2 < 1-Q(121,200)**2
 assert Q(896,1000)**2>(1+Q(121,200))/2
 assert Q(444,1000)**2<(1-Q(121,200))/2
 assert Q(19,100)>Q(121,200)*Q(896,1000)-Q(796,1000)*Q(444,1000)
 assert Q(981,1000)**2<1-Q(19,100)**2
 # lower bounds for derivative/k, two intervals of a
 assert Q(796,1000)-Q(19,100)*Q(121,200)/Q(981,1000)>Q(678,1000)
 assert 1-Q(85,100)**2>Q(526,1000)**2
 assert 1-Q(85,100)**2<Q(527,1000)**2
 assert Q(85,100)-Q(19,100)*Q(527,1000)/Q(981,1000)>Q(747,1000)
 assert 2*Q(678,1000)*(1+Q(526,1000))**3>4*(Q(896,1000)+Q(19,100))
 assert 2*Q(747,1000)*(1+Q(444,1000))**3>4*(Q(896,1000)+Q(19,100))
 # tail at k=13. For r in [.444,.5], 8 r (1-r)^2 >=1 (decreasing for r>1/3).
 r=Q(1,2);assert 8*r*(1-r)**2==1
 k=13
 rhs=8+4*I(Q(1,2)).pow(k)+8*((2+root2)*Q(1,4)).pow(k)+8*((2-root2)*Q(1,4)).pow(k)
 assert I(2*Q(9,8)**k).lo>rhs.hi
 print('constants and k>=13 tail: PASS',flush=True)

def run(budget=100000):
 # bounds deliberately rational and expanded. No need for b=0 to be non-colliding.
 stack=[((I(Q(796,1000),Q(896,1000)),I(-Q(896,1000),Q(896,1000)),I(-Q(896,1000),0)),0)]
 nodes=ng=nc=0;maxdepth=0;min_margin=None;min_by={k:10**100 for k in ks};t0=time.time()
 while stack and nodes<budget:
  box,dep=stack.pop();nodes+=1;maxdepth=max(maxdepth,dep);a,c,d=box
  if not feasible(a,c,d):ng+=1;continue
  A,C,D,cd,R2=shells(a,c,d);ac=a*c;ad=a*d
  ok=True;vals=[]
  for k in ks:
   v=moment(A,C,D,cd,R2,ac,ad,k).lo-ref[k].hi
   if v<=0:ok=False;break
   vals.append((k,v))
  if ok:
   nc+=1
   for k,v in vals:min_by[k]=min(min_by[k],v)
   continue
  if dep>=60:print('depth limit',box,k,v);stack.append((box,dep));break
  # Split largest physical width, deterministic.
  j=max(range(3),key=lambda j:box[j].hi-box[j].lo)
  x,y=box[j].split();bb=list(box);bb[j]=y;stack.append((tuple(bb),dep+1));bb[j]=x;stack.append((tuple(bb),dep+1))
  if nodes%10000==0:print('nodes',nodes,'pending',len(stack),'seconds',time.time()-t0,flush=True)
 result={'nodes':nodes,'geometric_leaves':ng,'moment_leaves':nc,'maxdepth':maxdepth,'remaining':len(stack),'min_margin_by_k':{k:min_by[k]/S for k in ks},'seconds':time.time()-t0}
 print(result,flush=True);Path('samesign49_result.json').write_text(json.dumps(result,indent=2))
 assert not stack,'budget exhausted, no theorem'
if __name__=='__main__':check_constants();run()
