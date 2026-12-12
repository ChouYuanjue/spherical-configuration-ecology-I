"""Exact rational certificate: all-degree two-point relaxation obstruction.
Pair (a,b) means a+b sqrt(D). Conjugate pair sum = 2a.
No scipy, no external numeric solver.
"""
from fractions import Fraction as F
from pathlib import Path
import json
D=F(9223,120000); a=F(-81,100); b=F(-18,25); q=F(3,10); m=F(-37,200)
assert a+b+2*m+3*q==-1
assert a*a+b*b+2*(m*m+D)+3*q*q==F(5,3)
# both conjugate roots in (-.81,.3)
assert D < (m-a)**2 and D < (q-m)**2

def sub(a,b):return (a[0]-b[0],a[1]-b[1])
def mul(a,b):return (a[0]*b[0]+D*a[1]*b[1],a[0]*b[1]+a[1]*b[0])
def scale(a,b):return (a[0]*b,a[1]*b)
def leg(t,n):
 out=[(F(1),F(0)),t]
 for k in range(1,n):out.append(scale(sub(scale(mul(t,out[-1]),2*k+1),scale(out[-2],k)),F(1,k+1)))
 return out
N=256
p=[leg((t,F(0)),N-1) for t in (a,b,q)];v=leg((m,F(1)),N-1)
values=[8*(1+p[0][k][0]+p[1][k][0]+3*p[2][k][0]+2*v[k][0]) for k in range(N)]
assert values[0]==64 and values[1]==values[2]==0
assert min(values[3:])>0
k=min(range(3,N),key=lambda k:values[k]);assert values[k]>F(3,2)
# |P_n(t)| <= sqrt(pi/(2 n (1-t^2))) by Laplace integral.
# pi < 22/7, n >= N, |t|<=.81; bound strictly less than 1/7.
tail=F(22,7)/(2*N*(1-a*a));assert tail<F(1,49)
print('sum of row inner products=-1, sum of squares=5/3, M2=20/3')
print('min S_l, 3<=l<=255:',k,float(values[k]));print('tail upper bound squared',tail,float(tail))
(Path(__file__).parent/'twopoint40.json').write_text(json.dumps(dict(row_values=[str(a),str(b),f'{m}-sqrt({D})',f'{m}+sqrt({D})',str(q),str(q),str(q)],N=N,min_degree=k,min_exact=str(values[k]),tail_squared=str(tail),all_checked_values=[str(x) for x in values]),indent=2))
