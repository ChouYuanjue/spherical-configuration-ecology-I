"""Uniform force exclusions for 7-point staggered triangular rings.
Assume 2/25<=a<=9/25, 1/2<=b<=18/25, heights a,-b.
This program certifies that the gradient of E_f cannot vanish outside
(21/100,31/100)x(58/100,69/100), for every nonconstant CM f.
The direction selector uses floating point ONLY to propose integer directions.
Every box is then independently verified using exact integer interval arithmetic.
"""
from fractions import Fraction as F
from math import sqrt, atan2, pi, cos, sin
from math import isqrt, factorial
S=1<<120
class I:
    def __init__(self,a,b=None):
        if b is not None: self.lo,self.hi=a,b
        else:
            a=F(a); self.lo=a.numerator*S//a.denominator; self.hi=-((-a.numerator*S)//a.denominator)
        assert self.lo<=self.hi
    def __add__(self,b):
        if not isinstance(b,I):b=I(b)
        return I(self.lo+b.lo,self.hi+b.hi)
    __radd__=__add__
    def __neg__(self):return I(-self.hi,-self.lo)
    def __sub__(self,b):return self+-b if isinstance(b,I) else self+-I(b)
    def __rsub__(self,b):return I(b)+-self
    def __mul__(self,b):
        if not isinstance(b,I):b=I(b)
        p=[a*c for a in (self.lo,self.hi) for c in (b.lo,b.hi)]
        return I(min(p)//S,-((-max(p))//S))
    __rmul__=__mul__
    def inv(self):
        assert self.lo>0 or self.hi<0
        return I(S*S//self.hi,-((-S*S)//self.lo))
    def __truediv__(self,b):return self*(b if isinstance(b,I) else I(b)).inv()
    def sqrt(self):
        assert self.lo>=0
        a=isqrt(self.lo*S); b=isqrt(self.hi*S)
        return I(a,b+(b*b<self.hi*S))


def data(a,b):
    R=((1-a*a)*(1-b*b)).sqrt()
    A=a*(1-b*b)/R; B=b*(1-a*a)/R
    t=[a,-b,(3*a*a-1)/2,(3*b*b-1)/2,-a*b+R/2,-a*b-R]
    dx=[I(1),I(0),3*a,I(0),-2*b-A,-b+A]
    dy=[I(0),I(-1),I(0),3*b,-2*a-B,-a+B]
    return [1+x for x in t],dx,dy

def suggest(a,b):
    R=sqrt((1-a*a)*(1-b*b)); A=a*(1-b*b)/R; B=b*(1-a*a)/R
    t=[1+a,1-b,(1+3*a*a)/2,(1+3*b*b)/2,1-a*b+R/2,1-a*b-R]
    dx=[1,0,3*a,0,-2*b-A,-b+A];dy=[0,-1,0,3*b,-2*a-B,-a+B]
    vmax=max(t);q=[max(0.,x)/vmax for x in t]
    angles=[]
    for n in list(range(100))+[125,160,200,300,500,1000,2000,5000,100000]:
        if n==0:
            x=1+3*a-3*b;y=-x
        else:
            x=sum(c*z**n for c,z in zip(dx,q));y=sum(c*z**n for c,z in zip(dy,q))
        if abs(x)+abs(y)>1e-15:angles.append(atan2(y,x))
    angles.sort(); gaps=[angles[i+1]-angles[i] for i in range(len(angles)-1)]+[angles[0]+2*pi-angles[-1]]
    j=max(range(len(gaps)),key=lambda i:gaps[i]); th=angles[j]+gaps[j]/2+pi
    v=(round(10**6*cos(th)),round(10**6*sin(th)))
    return [v,(1,1),(-1,-1),(1,0),(-1,0),(0,1),(0,-1)]

def proves(a,b,data_,u,v):
    # n=0 is exact: gradient / 3 for g=1 is (S0,-S0).
    if ((u-v)*(1+3*a-3*b)).lo<0:return False
    x,dx,dy=data_
    c=[(u*xx+v*yy).lo for xx,yy in zip(dx,dy)]
    # Lower bound term-by-term at all nonnegative integer powers.
    bases=[max(0,z.lo) if cc>=0 else max(0,z.hi) for z,cc in zip(x,c)]
    pos=[i for i in range(6) if c[i]>0 and bases[i]>0]
    neg=[i for i in range(6) if c[i]<0 and bases[i]>0]
    if not pos:return False
    top=max(pos,key=lambda i:bases[i]);t=bases[top]
    if any(bases[i]>=t for i in neg):return False
    # For every n>=1, prove the lower bound positive up to a tail index.
    # Powers are exact integers, with common denominator S^n.
    p=bases[:]
    for n in range(1,257):
        minus=sum(-c[i]*p[i] for i in neg)
        if sum(c[i]*p[i] for i in pos)<=minus:return False
        # For all later n the negative/leading-positive ratios decrease.
        if c[top]*p[top]>minus:return True
        p=[z*w for z,w in zip(p,bases)]
    return False

def ends(a,b):return (I(a).lo,I(b).hi)
def check(label,A,B):
    stack=[(A,B,0)];leaves=0;maxdepth=0
    while stack:
        a,b,d=stack.pop(); x=I(*a);y=I(*b);D=data(x,y)
        # Proposed directions are not trusted: each is tested over the entire box.
        if any(proves(x,y,D,u,v) for u,v in suggest((a[0]+a[1])/(2*S),(b[0]+b[1])/(2*S))):
            leaves+=1;maxdepth=max(maxdepth,d);continue
        assert d<45,(label,a,b)
        if a[1]-a[0]>=b[1]-b[0]:
            m=(a[0]+a[1])//2;assert a[0]<m<a[1]
            stack.extend([((a[0],m),b,d+1),((m,a[1]),b,d+1)])
        else:
            m=(b[0]+b[1])//2;assert b[0]<m<b[1]
            stack.extend([(a,(b[0],m),d+1),(a,(m,b[1]),d+1)])
    print('PASS',label,'leaves',leaves,'maxdepth',maxdepth,flush=True)
    return leaves

if __name__=='__main__':
    aa=ends(F(2,25),F(9,25));bb=ends(F(1,2),F(18,25))
    n=0
    n+=check('a<=21/100',ends(F(2,25),F(21,100)),bb)
    n+=check('a>=31/100',ends(F(31,100),F(9,25)),bb)
    n+=check('b<=58/100',aa,ends(F(1,2),F(58,100)))
    n+=check('b>=69/100',aa,ends(F(69,100),F(18,25)))
    print('PASS ALL: leaves',n)

    # Fixed rational atlas, mesh 1/500. Excluded cells have a verified
    # separating direction; retained cells are NOT claimed realizable.
    # Optional --atlas prints a compressed mask of retained cells.
    import sys
    if '--atlas' in sys.argv:
        mask=[];excluded=0
        for i in range(105,155):
            row=[]
            for j in range(290,345):
                A=ends(F(i,500),F(i+1,500)); B=ends(F(j,500),F(j+1,500))
                x=I(*A); y=I(*B); D=data(x,y)
                ok=any(proves(x,y,D,u,v) for u,v in suggest((2*i+1)/1000,(2*j+1)/1000))
                row.append('.' if ok else '#'); excluded+=int(ok)
            mask.append(''.join(row))
        print('Atlas: a increases by row; b increases by column; #=unresolved')
        for row in mask: print(row)
        print('Atlas excluded',excluded,'of',50*55,'cells; retained',50*55-excluded)

