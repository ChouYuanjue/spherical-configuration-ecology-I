"""Exact polynomial checks for the unconditional classification of eight-point
spherical 3-designs in S^2. Requires SymPy. All computations are symbolic.
The geometric reduction and Vandermonde/residue arguments are in the text.
"""
import sympy as s
z,b,c=s.symbols('z b c')
Q=b*z**4+c*z**2+b
relation=4*b*b-(c-1)*(c-3)
# A^2+B^2=2(c-1); b*Tmoment=-(2/3)(A^2+B^2-4).
# Use b^2=(c-1)(c-3)/4 to express Tmoment with no division by b.
M=-s.Rational(16,3)*b/(c-1)
S=-s.Rational(8,3)*b*z-c*M*z-b*M*z**3
T=48*b*z**2-8*(c-3)
remainder=s.rem(3*s.diff(Q,z)*S-T,Q,z)
num=s.together(remainder).as_numer_denom()[0]
assert s.rem(s.expand(num),relation,b)==0
# L is twice the symmetric-square differential operator obtained by
# differentiating the bilinear polynomial identity.
def L(P):
    return s.Poly(s.expand(2*Q**2*s.diff(P,z,3)-9*Q*s.diff(Q,z)*s.diff(P,z,2)
        +(2*T*Q-3*Q*s.diff(Q,z,2)+12*s.diff(Q,z)**2)*s.diff(P,z)
        +(s.diff(T,z)*Q-4*T*s.diff(Q,z))*P),z)
mat=s.Matrix([[L(z**j).coeff_monomial(z**i) for j in (1,3,5,7)] for i in (0,2,4,6)])
expected=945*(c-3)**2*(c-1)**2*(4*c-3)**2*(64*c*c-288*c+393)
assert s.rem(s.expand(mat.det()-expected),relation,b)==0
h=s.symbols('h',nonnegative=True)
assert s.Poly(s.expand((64*c*c-288*c+393).subs(c,h+3)),h).as_expr()==64*h*h+96*h+105
print('PASS: T congruence and exact odd-part determinant factorization.')
print('For c>3 the determinant is strictly positive.')
print('Odd coefficient matrix:')
print(mat)
