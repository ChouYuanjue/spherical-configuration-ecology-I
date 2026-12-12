"""Exact interval certificate for the seven-point
C3v latitude energy on [a*,.31] x [.58,.69].
All comparisons use directed-rounded integer intervals; no floating point.
See accompanying proof for reduction of the infinite tail n>=15.
Run with Python 3, without -O. No external packages.
"""
from fractions import Fraction as Q
from math import isqrt
S=1<<64
class I:
    __slots__=('l','h')
    def __init__(self,x):
        if isinstance(x,I): self.l,self.h=x.l,x.h;return
        q=Q(x);self.l=q.numerator*S//q.denominator;self.h=-((-q.numerator*S)//q.denominator)
    @classmethod
    def raw(cls,l,h):
        assert l<=h
        obj=object.__new__(cls);obj.l=l;obj.h=h;return obj
    @classmethod
    def bounds(cls,l,h): return cls.raw(cls(l).l,cls(h).h)
    def __add__(self,x):
        x=I(x);return I.raw(self.l+x.l,self.h+x.h)
    __radd__=__add__
    def __neg__(self):return I.raw(-self.h,-self.l)
    def __sub__(self,x):return self+-I(x)
    def __rsub__(self,x):return I(x)+-self
    def __mul__(self,x):
        x=I(x);v=[a*b for a in (self.l,self.h) for b in (x.l,x.h)]
        return I.raw(min(v)//S,-((-max(v))//S))
    __rmul__=__mul__
    def __truediv__(self,x):
        x=I(x);assert x.l*x.h>0
        v=[Q(a*S,b) for a in (self.l,self.h) for b in (x.l,x.h)]
        lo,hi=min(v),max(v);return I.raw(lo.numerator//lo.denominator,-((-hi.numerator)//hi.denominator))
    def __rtruediv__(self,x):return I(x)/self
    def __pow__(self,n):
        assert isinstance(n,int) and n>=0
        if n==0:return I(1)
        # Exact range of integer powers, rounded outward once.
        lo,hi=self.l,self.h
        vals=[lo**n,hi**n]
        if n%2==0 and lo<=0<=hi:vals.append(0)
        den=S**(n-1)
        return I.raw(min(vals)//den,-((-max(vals))//den))
    def sqrt(self):
        assert self.l>=0
        lo=isqrt(self.l*S);hi=isqrt(self.h*S)
        if hi*hi<self.h*S:hi+=1
        return I.raw(lo,hi)
    def gt(self,x):return self.l>I(x).h
    def lt(self,x):return self.h<I(x).l

def data(a,b):
    r2=1-a**2;R2=1-b**2;r=r2.sqrt();R=R2.sqrt();w=r*R
    x=a/r;y=b/R
    A=a*R/r;B=b*r/R
    u=(3*a**2-1)/2;v=(3*b**2-1)/2;c=-a*b+w/2;d=-a*b-w
    p=b+A/2;q=a+B/2
    hA=R/(2*r**3);hB=r/(2*R**3);hC=1-a*b/(2*w)
    P=-(4*x**4+8*x**3*y+12*x**2*y**2-3*x**2+8*x*y**3-12*x*y+4*y**4-3*y**2)/8
    Py=-x**3-3*x**2*y-3*x*y**2+Q(3,2)*x-2*y**3+Q(3,4)*y
    return r,R,w,A,B,u,v,c,d,p,q,hA,hB,hC,x,y,P,Py

def cover(name,domain,test):
    stack=[(domain,0)];leaves=0;nodes=0;maxdepth=0
    while stack:
        (al,ah,bl,bh),dep=stack.pop();nodes+=1
        a=I.bounds(al,ah);b=I.bounds(bl,bh)
        if test(a,b):leaves+=1;maxdepth=max(maxdepth,dep);continue
        assert dep<36,(name,'unresolved',al,ah,bl,bh)
        if ah-al>=bh-bl:
            mid=(al+ah)/2;stack.extend([((al,mid,bl,bh),dep+1),((mid,ah,bl,bh),dep+1)])
        else:
            mid=(bl+bh)/2;stack.extend([((al,ah,bl,mid),dep+1),((al,ah,mid,bh),dep+1)])
    print(name,': nodes',nodes,'leaves',leaves,'maxdepth',maxdepth,flush=True)

def domain(a,b,c,d):return tuple(Q(z) for z in (a,b,c,d))
D=domain('.21','.31','.58','.69')
# a* is the unique root of this decreasing cubic in [.21,.31].
pol=lambda a:3*a**3-9*a**2-3*a+1
bc=lambda a:(1-5*a*a)/(1+3*a*a)
assert pol(Q('.21013'))>0>pol(Q('.21014'))
assert bc(Q('.21014'))>Q('.688') and bc(Q('.21013'))<Q('.69')
# Check the two direction tests needed to exclude a<=a* at stationary points.
def force_a(a,b):
    r,R,w,A,B,u,v,c,d,p,q,hA,hB,hC,x,y,P,Py=data(a,b)
    if not ((u-d).gt(0) and (c-u).gt(0) and (b-A).gt(0)):return False
    th=(u-d)/(c-d)
    return (1-2*p+3*a*th).lt(0) and (3*a*(1-th)-(b-A)).lt(0)
cover('a-force chord test (when c>=a)',domain('.21','.211','.58','.69'),force_a)

def force_b(a,b):
    r,R,w,A,B,u,v,c,d,p,q,hA,hB,hC,x,y,P,Py=data(a,b)
    if not ((-b-d).gt(0) and (v+b).gt(0) and (3*b-3*a-1).gt(0)):return False
    th=(-b-d)/(v-d)
    return (3*b-2*a-B-th).gt(0)
cover('b-force chord test (when c<a, a<=a*)',domain('.21','.211','.688','.69'),force_b)

def tail(a,b):
    r,R,w,A,B,u,v,c,d,p,q,hA,hB,hC,x,y,P,Py=data(a,b)
    return ((w*P).gt(-Q(1,10)) and q.gt(Q(1,2)) and hB.lt(Q(3,2)) and
            (hA*hB-hC**2).gt(-Q(1,2)) and c.lt(Q('.31')) and
            (-y*P+(1+y**2)*Py+Q(4,5)*(x+y/2)).lt(0))
cover('all-tail constants and derivative D_b<-(4/5)q',D,tail)

# Hessian divided by n of the nth shifted moment.
def finite(a,b):
    r,R,w,A,B,u,v,c,d,p,q,hA,hB,hC,x,y,P,Py=data(a,b)
    # multiplicity, t, dt/da, dt/db, t_aa,t_ab,t_bb
    terms=[(3,a,I(1),I(0),I(0),I(0),I(0)),
           (3,-b,I(0),I(-1),I(0),I(0),I(0)),
           (3,u,3*a,I(0),I(3),I(0),I(0)),
           (3,v,I(0),3*b,I(0),I(0),I(3)),
           (6,c,-p,-q,-hA,-hC,-hB),
           (3,d,-b+A,-a+B,2*hA,-1-a*b/w,2*hB)]
    for n in range(2,15):
        h11=I(0);h12=I(0);h22=I(0)
        for m,t,x1,x2,t11,t12,t22 in terms:
            if not (1+t).gt(0):return False
            weight=m*(1+t)**(n-2)
            h11+=weight*((1+t)*t11+(n-1)*x1**2)
            h12+=weight*((1+t)*t12+(n-1)*x1*x2)
            h22+=weight*((1+t)*t22+(n-1)*x2**2)
        if not (h11.gt(0) and (h11*h22-h12**2).gt(0)):return False
    return True
cover('positive Hessian, all powers n=2,...,14',D,finite)
# The old rectangle really contains a nonconvex corner for sufficiently hard
# Gaussian exponents: c is the unique largest edge value and the transverse
# curvature of c has negative sign at this rational point.
a,b=I('.21001'),I('.68806')
r,R,w,A,B,u,v,c,d,p,q,hA,hB,hC,x,y,P,Py=data(a,b)
assert all((c-t).gt(0) for t in (a,-b,u,v,d)) and (w*P).lt(0)
print('old rectangle: hard-spectrum nonconvex point rigorously verified',flush=True)
print('PASS: analytic n=1 and n>=15 steps are given in the accompanying proof.',flush=True)

