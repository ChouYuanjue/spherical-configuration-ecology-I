"""Rational checks for reduction.md. No transcendental library or data files."""
from fractions import Fraction as F
from math import factorial
def atan(x,n):
    return sum((-1)**i*x**(2*i+1)/(2*i+1) for i in range(n+1))
def cosine(x,n=7):
    return sum((-1)**i*x**(2*i)/factorial(2*i) for i in range(n+1))
bar=F(3217,1024)
assert bar-F(1,100000)<16*atan(F(1,5),13)-4*atan(F(1,239),6)
assert bar>16*atan(F(1,5),14)-4*atan(F(1,239),5)
for a,t in [(1034,530),(1195,389)]:
    assert cosine(F(a,1024))>F(t,1000)
assert F('.465')**2<F('.235')<F('.485')**2
assert F('.614')**2 < F('.56')**2*2*(1-F('.614')**2)
print("PASS geometry and angle bounds")
assert 2*(F('1.707107')-1)**2>1
assert 4*F(1,2)**64+8*F('.293')**64<F('0.000000001')
K=F('8.000002')+8*(F('1.707107')*735/1265)**64
assert K<F('12.75')
assert (F(1389,1000)*3/4)**64>F('13.7')
assert F(1319,1265)**64>F('14.5')
assert (1+F(55,1325))**64>F('13.5')
print("PASS tail bounds")
# Bridge to the stationary theorem.
t=F('.28')
assert F('.530')**2>t
assert F('.651')**2>(1+t)/2-F('.466')**2
assert F('.03')*(F('.530')+F('.651'))/F('.60')<F('.060')
assert F('.596')**2<(1-t)/2-F('.03')**2-F('.060')**2
assert F('.898')**2<1-F(7,16)**2-F('.03')**2
assert F('.596')*F('.898')-F('.530')*F(7,16)-F('.03')**2>t
print("PASS stationary box inclusion")