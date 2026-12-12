"""Exact bounds for the excluded corner of the initial M451/M452 draft."""
from fractions import Fraction as F
from math import isqrt
def sqrt_bounds(x):
    s=10**24
    u=isqrt(x.numerator*s*s//x.denominator)
    l,h=F(u,s),F(u+1,s)
    if not 0<l: raise ValueError(x)
    if not l*l<=x<h*h:raise ValueError(x)
    return l,h
a,b=F(21,100),F(68808,100000)
r,R=sqrt_bounds(1-a*a),sqrt_bounds(1-b*b)
w=[r[i]*R[i] for i in (0,1)]
p=[b+a*R[i]/(2*r[1-i]) for i in (0,1)]
q=[a+b*r[i]/(2*R[1-i]) for i in (0,1)]
c=[-a*b+x/2 for x in w]
def D(i):
    j=1-i
    return 2*(1-a*b/(2*w[i]))*p[i]*q[i]-R[j]*q[j]**2/(2*r[i]**3)-r[j]*p[j]**2/(2*R[i]**3)
if not (max(a,-b,(3*a*a-1)/2,(3*b*b-1)/2,-a*b-w[0])<c[0]
    and F('0.21023029')<c[0]<=c[1]<F('0.21023030')
    and F('-0.00005365')<D(0)<=D(1)<F('-0.00005364')):
    raise SystemExit('bound failed')
print('Exact comparison passed: c strictly largest, -0.00005365 < D < -0.00005364')
