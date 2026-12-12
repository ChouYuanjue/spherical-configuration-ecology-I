"""Exact polynomial identities for the design and contact calculations. No global numerical optimization."""
import sympy as s
from itertools import combinations
q,e=s.symbols('q e', real=True)
delta=s.Rational(1,3)-3*q*q
Mstar=s.Rational(20,3)+12*delta**2
Msq=s.Rational(20,3)+48*e**2
assert s.expand(Msq-Mstar.subs(q,s.Rational(1,3)-e))==144*e**3-108*e**4
print('square gap:',144*e**3-108*e**4)
a,b,k=s.symbols('a b k',real=True); c=-a-b
S=[s.Rational(2,3)+x for x in (a,b,c)]; L=[x*x-k for x in S]; R=a*a+b*b+c*c
D=2*sum(L[i]*L[j] for i,j in combinations(range(3),2))-sum(x*x for x in L)
assert s.expand(D-(3*(k-s.Rational(4,9))**2-(s.Rational(8,3)+2*k)*R-16*a*b*c))==0
assert s.expand(D.subs({a:-delta/2,b:-delta/2,k:4*q*q}))==0
print('Heron identity and target equality checked')
# Local angular selection; n0=(-1,-1,2)/sqrt6, v=(1,-1,0)/sqrt2.
x,y=s.symbols('x y',real=True)
n=[-x/s.sqrt(6)+y/s.sqrt(2),-x/s.sqrt(6)-y/s.sqrt(2),2*x/s.sqrt(6)]
A=[6*z*z-2 for z in n]
P=s.expand(s.prod(A))
assert s.rem(P-2*(32*x**6-48*x**4+18*x*x-1), y*y+x*x-1,y)==0
print('angular product = 2 cos(6 theta)')
for j in range(3):
    A0=[-1,-1,2]; n0=[s.Rational(1,6),s.Rational(1,6),s.Rational(2,3)]
    deriv=2*sum(A0[i]*((int(i==j))+2*n0[i]-1) for i in range(3))
    assert deriv==2*(A0[j]+2)
    print('scaled slack derivative',j,deriv)
# Ring chart differential: heights dz, angles dp; h and R nonzero.
h,r=s.symbols('h r', positive=True)
z=s.symbols('z0:4'); p=s.symbols('p0:4'); a0=[0,s.pi/2,s.pi,3*s.pi/2]
rows=[h*(z[i]+z[(i+1)%4])+r*r*(p[i]-p[(i+1)%4]) for i in range(4)]
rows += [sum((-h/r*z[i]*s.cos(a0[i])-r*p[i]*s.sin(a0[i])) for i in range(4)),sum((-h/r*z[i]*s.sin(a0[i])+r*p[i]*s.cos(a0[i])) for i in range(4)),sum((-1)**i*z[i] for i in range(4))/4,p[0]]
M=s.linear_eq_to_matrix(rows,z+p)[0]; det=s.factor(M.det()); assert det!=0
print('ring chart determinant:',det)
# 7 C2v shells (seven-point design). Exact algebraic real signs via RootOf isolations / algebraic expressions.
a=(-1-s.sqrt(14))/6; b=-(1+2*a)/4; R=1-a*a; U=(s.Rational(7,3)-2*R)/4; V=s.Rational(7,12)
shell=[a,b,2*a*a-1,1-2*U,1-2*V,2*b*b-1,a*b+s.sqrt(R*U),a*b-s.sqrt(R*U)]
# Use explicit rational bounds for sqrt14 and sqrt(RU).
lo=s.Rational(3741657386773,10**12); hi=s.Rational(3741657386774,10**12)
assert lo*lo<14<hi*hi
# Rational interval class, endpoint arithmetic; square root bounds by integer isqrt.
from math import isqrt
class I:
    def __init__(self,l,h=None):self.l=s.Rational(l);self.h=s.Rational(l if h is None else h)
    def __add__(self,o):
        o=o if isinstance(o,I) else I(o);return I(self.l+o.l,self.h+o.h)
    __radd__=__add__
    def __neg__(self):return I(-self.h,-self.l)
    def __sub__(self,o):return self+-o if isinstance(o,I) else self+I(-o)
    def __rsub__(self,o):return I(o)+(-self)
    def __mul__(self,o):
        o=o if isinstance(o,I) else I(o);v=[self.l*o.l,self.l*o.h,self.h*o.l,self.h*o.h];return I(min(v),max(v))
    __rmul__=__mul__
    def __truediv__(self,o):return self*s.Rational(1,o)
    def sqrt(self):
        assert self.l>=0
        B=10**15
        def L(t):return isqrt(int(t*B*B))
        return I(s.Rational(L(self.l),B),s.Rational(L(self.h)+1,B))
A=(-1-I(lo,hi))/6; B=(-1-2*A)/4; R=1-A*A; U=(s.Rational(7,3)-2*R)/4
shellI=[A,B,2*A*A-1,1-2*U,I(1-2*V),2*B*B-1,A*B+(R*U).sqrt(),A*B-(R*U).sqrt()]
for i,j in combinations(range(8),2): assert shellI[i].h<shellI[j].l or shellI[j].h<shellI[i].l
print('8 exact disjoint shell intervals at 7 C2v design:')
for v in shellI: print(float(v.l),float(v.h))
# 7 Cs one-fixed mirror design tensor: exact trig param using c,s and 120-degree orbit.
C,S=s.symbols('C S',real=True); rt=s.sqrt(3); angles=[(C,S),(-C/2-rt*S/2,rt*C/2-S/2),(-C/2+rt*S/2,-rt*C/2-S/2)]
pts=[(-s.Rational(1,6)+s.sqrt(14)*c/6,s.sqrt(7)*ss/3) for c,ss in angles]
# z-pairs: third moment with odd z vanish; even z=0 or 2.
T={}
from math import factorial
norm=0
for i in range(4):
    for j in range(4-i):
        k=3-i-j
        if k%2:continue
        v=(1 if i==3 else 0)+2*sum(x**i*y**j*(1-x*x-y*y)**(k//2) for x,y in pts)
        norm+=s.Rational(6,factorial(i)*factorial(j)*factorial(k))*s.expand(v)**2
c3=4*C**3-3*C
expect=(-343*c3**2+343*s.sqrt(14)*c3+2107)/648
assert s.rem(s.expand(norm-expect),S*S+C*C-1,S)==0
print('mirror 7 design third tensor formula checked')
print('ALL CHECKS PASSED')
