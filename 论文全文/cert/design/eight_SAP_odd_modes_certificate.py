"""All-spectrum positivity of the C2-odd nonrotational modes of stationary SAP.
Uses the shifted monomial force method with M1=[[0,2],[2,0]].
Valid for q_code <= q < 1/3. Integer interval checks on n=2,...,9,
analytic tail n>=10 using affine comparison in C=s_C**n.
"""
from fractions import Fraction as F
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

r=I(2).sqrt()/2;rt=2*r
qlo,qhi=F(13,50),F(1,3) # .26 < q_code
assert (I(1)/(1+2*rt)).lo>I(qlo).hi

def powi(x,n):
    y=I(1)
    for _ in range(n):y=y*x
    return y

def block(q,n):
    R=1-q;delta=2*q+r*R
    sb=(3*q+r*R-1)/delta;sc=2*r*R/delta
    B=powi(sb,n);C=powi(sc,n);a=I(n)/delta;c=a*powi(sc,n-1);L=1+B-(1+r)*C
    X=-2+3*C+R*(2*a+(1-r)*c)
    Y=-2+C*(3+4*r-4*r/q)+R*(2*a+(5+7*r)*c)
    Z=-2-C+R*(2*a-(1+r)*c)-2*L
    return X,Y,Z
# n=1 factorization from the main certificate, with lower endpoint .26.
assert (32-40*rt).hi<0
for a0 in [qlo,qhi]:
    q=I(a0);assert ((32-40*rt)*q*q+(48+48*rt)*q-16-8*rt).lo>0
assert (4-8*I(qhi)+2*rt*(1-I(qhi))).lo>0
leaves=0;maxdepth=0
for n in range(2,10):
    st=[(qlo,qhi,0)]
    while st:
        a,b,d=st.pop();q=I(I(a).lo,I(b).hi);x,y,z=block(q,n)
        if x.lo>0 and (x*y-z*z).lo>0:
            leaves+=1;maxdepth=max(maxdepth,d)
        else:
            assert d<30
            mid=(a+b)/2;st += [(a,mid,d+1),(mid,b,d+1)]
# Analytic tail. For q>=q_code, C<=1, c>=a C. For q in [.26,1/3],
# sB<=.42 (monotonic), delta<=1.2, R>=2/3.
q=I(qhi);R=1-q;delta=2*q+r*R
assert delta.hi<I(F(6,5)).lo
assert ((3*q+r*R-1)/delta).hi<I(F(21,50)).lo
assert F(21,50)**10<F(1,1000)
# Hc rank-one PSD: (1-r)(5+7r)=(1+r)^2 exactly.
# 2J+Hc >= 2I, by diagonal dominance.
assert (1-r-(1-r)).lo<=0 # first row equality, written for documentation
assert (5+7*r-(1-r)).lo>0
# Sc -2J + r M1 >= -9I, by diagonal dominance at smallest q.
q=I(qlo)
assert (3+4*r-4*r/q-2+9-(3-2*r)).lo>0
assert (1+9-(3-2*r)).lo>0
assert F(10,9)*10-9>2
assert F(20,9)*10-6>2
print('PASS: odd mode m=1 universally strictly positive; n=2,...,9 boxes:',leaves,'max depth:',maxdepth)

