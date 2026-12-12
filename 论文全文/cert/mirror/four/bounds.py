"""Chapter 11. Exact scalar checks, Python 3, standard library only."""
from fractions import Fraction as Q
from math import factorial as fac

if not __debug__:
    raise SystemExit("Run without -O")
def F(t):
    return Q(str(t))

# Machin's formula. The alternating sums end at indices 19 and 20.
def arc(a, k):
    return sum(Q((-1)**i, (2*i+1)*a**(2*i+1)) for i in range(k+1))

pl = 16*arc(5,19)-4*arc(239,20)
pu = 16*arc(5,20)-4*arc(239,19)
assert 3 < pl < pu < Q(3217,1024)
for p in (pl,pu):
    assert abs(p/2-Q("1.57079632679489661923")) < Q(1,10**19)
for j,T in [(1036,F(.53)), (1208,F(.379))]:
    v=Q(j,1024)
    assert sum((-v*v)**k/fac(2*k) for k in range(8)) > T
assert sum((-F(2.078)**2)**k/fac(2*k) for k in range(7)) < -F(.485)
assert F(.79)**18/fac(18)<Q(3,10**18)
print("angles and Taylor remainders: PASS")

assert F(.7071)**2<Q(1,2)<F(.7072)**2
assert F(.718)*F(1.7072)<F(1.282)
bound=8+Q(4,2**64)+8*(Q(718,1282)**64)*(F(1.7072)**64+F(.2929)**64)
assert bound<F(8.46)
assert (F(1.379)*3/4)**64>F(8.46)
assert (Q(1326,1282))**64>F(8.46)
assert (1+Q(46,1326))**64>F(8.46)
for i,u in [(13,9761),(10,9720),(Q(5,2),9509),(1,9371)]:
    assert Q(i,60)<Q(u,10000)**63
assert F(.96645)**(-63)>F(8.58)
print("all high powers and cube weights: PASS")
