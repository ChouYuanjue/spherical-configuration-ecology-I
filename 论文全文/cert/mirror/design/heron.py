"""Exact symbolic checks for the two sharp bounds. No numerical root finding."""
import sympy as S
q,x,y=S.symbols('q x y')
def zero(expr):
    assert S.cancel(expr)==0, S.factor(expr)
k=4*q**2
t=(1+q)/2
e=q**2/t
r=(1+q)/(2*(1+2*q))
a=t+e
d=S.Rational(2,3)
R=(q-1)*(3*q+1)**2*(8*q**2+q-1)/(6*(1+q)**2*(1+2*q))
zero(R-((t+e)**2+(1+r**2)*((1-e)**2-2*q**2/r)+4*q**2-S.Rational(4,3)))
zero(S.Rational(3,2)*(d-2*q)**2-R-(7*q**2+2*q-1)**2/(2*(q+1)**2*(2*q+1)))
A=a-d
zero(A-(3*q+1)*(5*q-1)/(6*(q+1)))
zero(6*A**2-R-q*(3*q+1)**2*(7*q**2+2*q-1)/((1+q)**2*(2*q+1)))
print('PASS first branch and endpoints')
v=[x,y,-x-y]
ss=[z+d for z in v]
u=[z*z-k for z in ss]
H=sum(u)**2-2*sum(z*z for z in u)
zero(H-(3*(k-d**2)**2-(4*d+2*k)*sum(z*z for z in v)-16*S.prod(v)))
def P(a,R):
    return 3*(k-d**2)**2-(4*d+2*k-8*a)*R-16*a**3
zero(P(A,R))
delta=1-3*q*q-d
zero(P(delta,S.Rational(3,2)*delta**2))
zero(d-delta-2*q-3*(q-S.Rational(1,3))**2)
zero(t*t-(1-3*q*q)*t+q*q-(3*q+1)*(2*q*q+3*q-1)/4)
print('PASS Heron identity and both equality polynomials')