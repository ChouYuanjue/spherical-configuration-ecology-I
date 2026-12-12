"""All nonconstant completely monotone potentials: if a seven-point global
minimizer has a 3-fold proper rotation, its two staggered rings have heights
 a and -b with 2/25<a<9/25 and 1/2<b<18/25.
The proof uses moment domination by the exact 7-point 2-design, plus a
uniform maximum-inner-product bound (see accompanying text).
Integer outward-rounded arithmetic; no floating point in proof.
"""
from math import isqrt
from fractions import Fraction as F
S=1<<72
W=(3,3,3,3,6,3)
def lo(q):return int(F(q)*S//1)
def hi(q):return -lo(-F(q))
def mul(a,b):return a*b//S
def mulhi(a,b):return -((-a*b)//S)
def rootlo(a):return isqrt(max(0,a*S))
def roothi(a):
    x=rootlo(a);return x+(x*x<a*S)
# Exact 2-design: heights x=(-1+sqrt7)/6 and y=(-1-sqrt7)/6.
# Its within-ring and cross inner products are algebraic; upper bounds
# for each shifted inner product use the monotonicity of the formulas.
s7l=rootlo(7*S);s7h=roothi(7*S);s21l=rootlo(21*S);s21h=roothi(21*S)
# interval on x and -y (positive)
xl=(s7l-S)//6;xh=-((S-s7h)//6)
yl=(s7l+S)//6;yh=-((-(s7h+S))//6)
ref=[S+xh,S-yl,-((-(S+3*mulhi(xh,xh)))//2),-((-(S+3*mulhi(yh,yh)))//2),hi(F(5,6))+(-(-s21h//12)),hi(F(5,6))-(s21l//6)]
# last two correspond to 1+xy+R/2 and 1+xy-R, R=sqrt21/6, xy=-1/6.
assert all(v>0 for v in ref)
assert max(ref)<lo(F(1277,1000))
N=60
T={n:sum(m*v**n for m,v in zip(W,ref)) for n in range(3,N+1)}
assert 3*lo(F(1277,1000))**N>T[N]
# Every excluded region has at least 3 edges with dot >=277/1000.
# same-sign: if a,b<=sqrt(5)/3, concavity in each coordinate gives
# ab+R/2 >=1/3 from the corners. Outside this square a within-ring dot >=1/3.
# opposite-sign: if a>=.36 or b>=.72 use pole/within-ring edge.
# If a<=.08 and b<=.72, cross dot is >= value at (.08,.72).
# If b<=.5 and a<=.277, cross dot is >= value at (.277,.5).
assert F(3,2)*F(18,25)**2-F(1,2)>F(277,1000)
def cross_positive(a,b):
    # Exact rational squared comparison to prove cross dot > .277
    return (1-a*a)*(1-b*b)>4*(F(277,1000)+a*b)**2
assert cross_positive(F(2,25),F(18,25))
assert cross_positive(F(277,1000),F(1,2))
def lower(A,B,same):
    a,b=A;c,d=B
    rlo=rootlo(mul(S-mulhi(b,b),S-mulhi(d,d)))
    rhi=roothi(mulhi(S-mul(a,a),S-mul(c,c)))
    ablo=mul(a,c);abhi=mulhi(b,d)
    uv=ablo if same else -abhi
    return [S-b if same else S+a,S-d,(S+3*mul(a,a))//2,(S+3*mul(c,c))//2,max(0,S+uv+rlo//2),max(0,S+uv-rhi)]
def check(label,A,B,same):
    stack=[(A,B,list(range(3,N)),0)];leaves=0;depth=0;nodes=0
    while stack:
        A,B,orders,d=stack.pop();nodes+=1
        V=lower(A,B,same)
        bad=[n for n in orders if sum(m*v**n for m,v in zip(W,V))<=T[n]]
        if not bad:
            leaves+=1;depth=max(depth,d);continue
        assert d<80,(label,A,B,bad)
        if A[1]-A[0]>=B[1]-B[0]:
            m=(A[0]+A[1])//2;assert A[0]<m<A[1]
            stack.extend([((A[0],m),B,bad,d+1),((m,A[1]),B,bad,d+1)])
        else:
            m=(B[0]+B[1])//2;assert B[0]<m<B[1]
            stack.extend([(A,(B[0],m),bad,d+1),(A,(m,B[1]),bad,d+1)])
    print('PASS',label,'nodes=',nodes,'leaves=',leaves,'maxdepth=',depth,flush=True)
check('same-side rings', (0,S),(0,S),True)
check('a<=.08',(0,hi(F(2,25))),(0,S),False)
check('a>=.36',(lo(F(9,25)),S),(0,S),False)
check('b<=.50',(0,S),(0,hi(F(1,2))),False)
check('b>=.72',(0,S),(lo(F(18,25)),S),False)
print('PASS: moments 3..59, and all n>=60 by the maximum-edge tail bound.')
