from fractions import Fraction as F
from math import isqrt, factorial
if not __debug__: raise RuntimeError("Keep assertions enabled")
def sqrt_bounds(x):
    assert x > 0
    n=10**18
    m=isqrt((x.numerator*n*n)//x.denominator)
    assert m*m<=x*n*n<(m+1)**2
    return F(m,n), F(m+1,n)

def constants():
    a,A=[(1+z)/6 for z in sqrt_bounds(F(14))]
    b,B=(2*a-1)/4,(2*A-1)/4
    r=sqrt_bounds(1-a*a)[1]
    r0=sqrt_bounds(1-A*A)[0]
    u=sqrt_bounds(1-b*b-F(7,12))[1]
    u0=sqrt_bounds(1-B*B-F(7,12))[0]
    upper=[-a,B,2*A*A-1,1-2*u0*u0,F(-1,6),2*B*B-1,-a*b+r*u,-a*b-r0*u0]
    cuts=[-790276,145139,249074,208797,-166666,-957869,270702,-500100]
    for val,t in zip(upper,cuts):
        assert val*10**6<=t
    assert F(4**38,factorial(38)) < F(1,2**45)
    assert 807**2>650000 and 843**2>710000
    print("PASS reference bounds and elementary constants",flush=True)

constants()
