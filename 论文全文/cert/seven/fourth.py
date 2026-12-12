"""Exact fourth term in Q(sqrt(5)); vertical mirror ray.
Vector components are relative to ex, sin(2pi/5) ey, ez.
"""
from fractions import Fraction as F
from itertools import combinations
class Q:
 def __init__(self,x,y=0):
  if isinstance(x,Q): self.a,self.b=x.a,x.b
  else: self.a,self.b=F(x),F(y)
 def __add__(x,y):
  y=Q(y);return Q(x.a+y.a,x.b+y.b)
 __radd__=__add__
 def __neg__(x):return Q(-x.a,-x.b)
 def __sub__(x,y):return x+-Q(y)
 def __rsub__(x,y):return Q(y)-x
 def __mul__(x,y):
  y=Q(y);return Q(x.a*y.a+5*x.b*y.b,x.a*y.b+x.b*y.a)
 __rmul__=__mul__
 def __truediv__(x,y):
  y=Q(y);d=y.a*y.a-5*y.b*y.b;return x*Q(y.a/d,-y.b/d)
 def __rtruediv__(x,y):return Q(y)/x
s2=Q(5,1)/8
u,v=Q(-1,1)/4,Q(-1,-1)/4
c=[Q(1),u,v,v,u]
s=[Q(0),Q(1),2*u,-2*u,Q(-1)]
def dot(x,y): return x[0]*y[0]+s2*x[1]*y[1]+x[2]*y[2]
def vec(x,y,z):return list(map(Q,[x,y,z]))
def mult(d,x):return [d*a for a in x]
def add(x,y):return [a+b for a,b in zip(x,y)]
def coefficient(p,a):
 X=[]
 for i in range(7):
  if i<5:
   b=vec(c[i],s[i],0); h=vec(0,0,c[(2*i)%5]); k=vec(-p*s2*s[i]*s[i],p*c[i]*s[i],0)
  else:
   b=vec(0,0,1 if i==5 else -1); h=vec(0,0,0); k=vec(a,0,0)
  l,m=dot(h,h),dot(k,k)
  X.append([b,mult(2,h),add(mult(2,k),mult(-2*l,b)),mult(-2*l,h),
            add(mult(-2*l,k),mult(2*l*l-2*m,b))])
 E=Q(0)
 for x,y in combinations(X,2):
  t=[sum(dot(x[j],y[k-j]) for j in range(k+1)) for k in range(5)]
  z=[1/(1-t[0])]
  for k in range(1,5):z.append(z[0]*sum(t[i]*z[k-i] for i in range(1,k+1)))
  E+=z[4]
 return E
for p,a in [(0,0),(1,0),(-1,0),(0,1),(0,-1),(1,1),(F(-45,26),F(-25,13))]:
 v=coefficient(p,a)
 assert v.b==0 and v.a==190+100*p+50*a+40*p*p-20*p*a+22*a*a
 print(p,a,v.a)
assert v.a==F(720,13)
