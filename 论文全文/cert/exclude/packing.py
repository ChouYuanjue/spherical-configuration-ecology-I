"""One-sided rational bounds for the two restricted packing comparisons."""
from fractions import Fraction as F
from math import isqrt
def lower_sqrt(x):
    z=10**20
    p=isqrt(x.numerator*z*z//x.denominator)
    assert F(p*p,z*z)<=x<F((p+1)**2,z*z)
    return F(p,z)
def upper_sqrt(x):return lower_sqrt(x)+F(1,10**20)
def series(x,n):
    a=s=F(1)
    for j in range(1,n+1):
        a=a*x/j
        s+=a
    return s
def check(N,r,levels,H,alpha,limit,gap):
    m=N*(N-1)//2
    assert sum(k for k,t in levels)==m and all(t<r for k,t in levels)
    if N==7:assert r<(5-upper_sqrt(17))/4
    else:assert r<(lower_sqrt(17)-3)/4
    def R(lam):return sum(k/series(lam*(r-t),36) for k,t in levels)
    soft=((-F(N,2)-r)/(m-1)-r)/2
    bound=1+(m-1)*series(soft,11)-R(F(1,2))+alpha*(1-R(2*H))
    assert R(H)<limit<1 and bound>gap
    print('PASS',N,'H',H,'ratio upper',float(R(H)),'mixed lower',float(bound))
a,b=F(21,100),-F(86,125)
u=(1-a*a)*(1-b*b)
check(7,F('.2192'),[(3,a),(3,b),(3,(3*a*a-1)/2),(3,(3*b*b-1)/2),
     (6,a*b+upper_sqrt(u)/2),(3,a*b-lower_sqrt(u))],
     275,F(1,2),F('.995812'),F('.02076469'))
sh=1/(1+2*lower_sqrt(2));sl=1/(1+2*upper_sqrt(2))
check(8,F('.280776'),[(16,sh),(4,2*sh-1),(8,-3*sl)],
     142,F(1),F('.993370'),F('.33328097'))
