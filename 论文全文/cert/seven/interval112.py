"""Minimal exact integer interval kernel, only standard library."""
import math
from math import factorial
from fractions import Fraction as F
S=1<<112
class I:
    __slots__=('lo','hi')
    def __init__(self,a=0,b=None,raw=False):
        if raw:self.lo,self.hi=a,b
        elif isinstance(a,I) and b is None:self.lo,self.hi=a.lo,a.hi
        else:
            a=F(a); b=a if b is None else F(b)
            self.lo=a.numerator*S//a.denominator; self.hi=-((-b.numerator*S)//b.denominator)
        assert self.lo<=self.hi
    def __add__(a,b):
        b=I(b);return I(a.lo+b.lo,a.hi+b.hi,True)
    __radd__=__add__
    def __neg__(a):return I(-a.hi,-a.lo,True)
    def __sub__(a,b):return a+-I(b)
    def __rsub__(a,b):return I(b)+-a
    def __mul__(a,b):
        b=I(b);v=(a.lo*b.lo,a.lo*b.hi,a.hi*b.lo,a.hi*b.hi);return I(min(v)//S,-((-max(v))//S),True)
    __rmul__=__mul__
    def inv(a):
        if a.lo<=0<=a.hi:raise ArithmeticError('zero denominator')
        return I(S*S//a.hi,-((-S*S)//a.lo),True)
    def __truediv__(a,b):return a*I(b).inv()
    def __rtruediv__(a,b):return I(b)*a.inv()
    def sqrt(a):
        if a.lo<0:raise ArithmeticError('negative sqrt')
        l=math.isqrt(a.lo*S);h=math.isqrt(a.hi*S);return I(l,h+(h*h<a.hi*S),True)
    def __pow__(a,n):
        if n<0:return a.inv()**(-n)
        x=I(1)
        while n:
            if n&1:x=x*a
            n//=2
            if n:a=a*a
        return x
    def upper(a):return I(a.hi,a.hi,True)
    def positive_upper(a):return I(max(0,a.hi),max(0,a.hi),True)
    def midpoint(a):return (a.lo+a.hi)/(2*S)
    def bound(a):return [str(F(a.lo,S)),str(F(a.hi,S))]

def exp_point(z):
 if z<0:return exp_point(-z).inv()
 # reduced argument <=1, exact directed rounding, bound remaining Taylor series
 k=0
 while z>(S<<k):k+=1
 t=I(F(z,S<<k));p=I(1);v=p
 for j in range(1,41):p=p*t/j;v=v+p
 v=I(v.lo,(v+I(F(2,factorial(41)))).hi,True)
 for j in range(k):v=v*v
 return v

def exp(x):return I(exp_point(x.lo).lo,exp_point(x.hi).hi,True)

def inf(x): return F(x.lo,S)
def sup(x): return F(x.hi,S)
def sq(x):
    if x.lo<=0<=x.hi:return I(0, max(F(x.lo,S)**2,F(x.hi,S)**2))
    return x*x
