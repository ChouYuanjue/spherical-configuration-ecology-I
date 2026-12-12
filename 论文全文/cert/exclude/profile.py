from fractions import Fraction as F
from math import isqrt, comb

class I:
    def __init__(self,a,b=None):
        if isinstance(a,I): self.l,self.h=a.l,a.h
        else: self.l,self.h=F(a),F(a if b is None else b)
        assert self.l<=self.h
    def __add__(self,o):
        o=I(o); return I(self.l+o.l,self.h+o.h)
    __radd__=__add__
    def __neg__(self): return I(-self.h,-self.l)
    def __sub__(self,o): return self+-I(o)
    def __rsub__(self,o): return I(o)+-self
    def __mul__(self,o):
        o=I(o); v=[x*y for x in (self.l,self.h) for y in (o.l,o.h)]
        return I(min(v),max(v))
    __rmul__=__mul__
    def __truediv__(self,o):
        o=I(o); assert o.l*o.h>0
        return self*I(1/o.h,1/o.l)
    def __pow__(self,n):
        assert n>=0 and isinstance(n,int)
        r=I(1)
        for _ in range(n): r=r*self
        return r

def root(n):
    scale=10**25
    k=isqrt(n*scale*scale)
    return I(F(k,scale),F(k+1,scale))

s7,s21,s2=root(7),root(21),root(2)
x,y=(s7-1)/6,(-s7-1)/6
Q7=[(3,x),(3,y),(3,(3*x*x-1)/2),(3,(3*y*y-1)/2),
    (6,-F(1,6)+s21/12),(3,-F(1,6)-s21/6)]
Q8=[(8,(-1-s2)/3),(4,I(-F(1,3))),(8,(-1+s2)/3),(8,I(F(1,3)))]

def M(Q,n): return sum(m*(1+t)**n for m,t in Q)

def mul(p,q):
    r=[F(0)]*(len(p)+len(q)-1)
    for i,a in enumerate(p):
        for j,b in enumerate(q): r[i+j]+=a*b
    return r

def add(p,q):
    r=[F(0)]*max(len(p),len(q))
    for j,x in enumerate(p):r[j]+=x
    for j,x in enumerate(q):r[j]+=x
    return r

def scale(c,p):return [c*x for x in p]
def ev(p,t):return sum(c*t**j for j,c in enumerate(p))

def hermite(n,a,b):
    f=lambda t:(1+t)**n
    g=lambda t:n*(1+t)**(n-1)
    w=b-a
    d2=(f(b)-f(a)-w*g(a))/w**2
    d3=(g(b)-g(a)-2*w*d2)/w**2
    u=[-a,F(1)]
    p=add([f(a)],scale(g(a),u))
    p=add(p,scale(d2,mul(u,u)))
    return add(p,scale(d3,mul(mul(u,u),[-b,F(1)])))


def rat(x): return F(str(x))
def sqrt_lower(x):
    scale=10**25
    k=isqrt((x.numerator*scale*scale)//x.denominator)
    a=F(k,scale)
    assert a*a<=x
    return a

def harmonic_defect(N,r,h,c):
    assert -1<=c<=h<=1
    a=2*c-1; b=2*c-c*c
    C=r*(h+1)*(h-c)**2+F(N,3)*a-N*c*c
    return max(C,0)**2/(F(4,5)+F(4,9)*a*a+F(5,9)*(F(3,5)-b)**2)

def quad(n,b):
    B=(n-1)*(1+b)**(n-2)
    C=(1+b)**(n-2)*(1+(2-n)*b)
    return [C,B+C,B]

def certify(N,k,tau,kind,params,cap=None):
    Q=Q7 if N==7 else Q8
    assert 0<tau<1 and max(t.h for _,t in Q)<tau
    base=[F(comb(N,2)),-F(N,2),(F(N*N,3)-N)/2,-F(N,2)]
    if kind=='cubic':
        c,a,b=map(rat,params)
        r,h=(2,sqrt_lower((1+tau)/2)) if cap is None else cap
        D=harmonic_defect(N,r,h,c)
        L3=F(comb(N,2))-F(7*N,2)+F(N*N,2)+D
        # Q8 has exactly the three-design baseline, irrespective of rounding.
        if N==7: assert L3>M(Q,3).h,(N,k,tau,'M3',L3-M(Q,3).h)
        start=4
    elif kind=='quadratic':
        b=rat(params[0]);start=3
    else: raise ValueError(kind)
    assert b<tau
    margins=[]
    for n in range(start,200):
        if k*(1+tau)**n>M(Q,n).h:
            print(N, 'cap' if cap else 'edges', cap[0] if cap else k, 'threshold',float(cap[1] if cap else tau), 'tail starts',n, 'min finite normalized gap', float(min(margins)) if margins else 'tail only')
            return
        if kind=='cubic':
            assert -1<=a<b
            p=hermite(n,a,b)
            gamma=min(p[1]/3,p[2]/3,p[3]);assert gamma>0
            lb=sum(v*z for v,z in zip(p,base))+gamma*D+k*((1+tau)**n-ev(p,tau))
        else:
            p=quad(n,b);assert p[1]>0 and p[2]>0
            lb=sum(v*z for v,z in zip(p,base))+k*((1+tau)**n-ev(p,tau))
        margin=lb-M(Q,n).h
        assert margin>0,(N,k,tau,cap,n,float(margin))
        margins.append(margin/(1+max(t.h for _,t in Q))**n)
    raise AssertionError('no tail cutoff')

# The bound is on the MEAN of the k largest off-diagonal inner products.
for N,k,t,c,a,b in [
 (7,1,.635,-.15,-.89,.06),(7,2,.57,-.15,-.965,-.015),
 (8,1,.605,-.1,-.765,.185),(8,2,.525,-.1,-.765,.16),
 (8,3,.48,-.1,-.765,.135),(8,4,.445,-.1,-.765,.11),
 (8,5,.415,-.25,-.765,.085),(8,6,.395,-.25,-.765,.085),
 (8,8,.36,-.25,-.79,.035),(8,10,.34,-.25,-.79,-.065),
 (8,12,.34,-.25,-.99,-.39)]:
    certify(N,k,rat(t),'cubic',(c,a,b))
for k,t,b in [(3,.55,-.11),(4,.475,-.14),(5,.42,-.175),(6,.375,-.21),(7,.34,-.25),(8,.305,-.285),(9,.28,-.345),(10,.28,-.515)]:
    certify(7,k,rat(t),'quadratic',(b,))
# A cap with r vertices forces its internal edge mean >= (r*h^2-1)/(r-1).
for N,r,h,c,a,b in [
 (7,3,.765,-.4,-.865,.035),(7,4,.68,-.8,-.865,.035),
 (7,5,.65,-.95,-.865,.035),(7,6,.63,-.95,-.865,.035),
 (8,3,.79,-.3,-.765,.16),(8,4,.72,-.575,-.765,.135),
 (8,5,.685,-.95,-.815,.11),(8,6,.67,-.95,-.815,.11),
 (8,7,.655,-.95,-.815,.11)]:
    h=rat(h);tau=(r*h*h-1)/(r-1)
    certify(N,comb(r,2),tau,'cubic',(c,a,b),cap=(r,h))
print('PASS: every listed profile and cap bound verified by rational arithmetic.')

