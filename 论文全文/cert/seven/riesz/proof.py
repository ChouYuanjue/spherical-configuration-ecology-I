"""Exact proof for seven points. Input: alejandrozarco/thomson-n7-log/riesz2,
Apache-2.0 (LICENSE). Standalone implementation for the accompanying derivation.
The only numerical types used in the certificate inequalities are int and Fraction.
"""
import json, itertools, math
from fractions import Fraction as F
from pathlib import Path
if not __debug__: raise RuntimeError("Assertions are required")
root=Path(__file__).resolve().parent

def matrix(a):
    return [[F(x) for x in row] for row in a]

def positive(a):
    # Lower triangle of fraction-free symmetric elimination. Exact leading minors.
    n=len(a)
    assert all(len(v)==n for v in a)
    assert all(a[i][j]==a[j][i] for i in range(n) for j in range(i))
    den=math.lcm(*(v.denominator for row in a for v in row))
    A=[[v.numerator*(den//v.denominator) for v in row] for row in a]
    d=1
    for k in range(n):
        e=A[k][k]
        assert e>0
        for i in range(k+1,n):
            for j in range(k+1,i+1):
                A[i][j],rem=divmod(e*A[i][j]-A[i][k]*A[j][k],d)
                assert rem==0
        d=e
    return a

def block(obj):
    # Accept either a full positive matrix or a rational congruence N R N^T.
    if not isinstance(obj,dict): return positive(matrix(obj))
    R=matrix(obj['red'])
    L=matrix(obj['L'])
    N=matrix(obj['N'])
    d=list(map(F,obj.get('d_piv',obj.get('d'))))
    n=len(R)
    assert all(x>=0 for x in d)
    assert len(d)==len(L)==n and all(len(x)==n for x in R+L+N)
    assert R==[list(z) for z in zip(*R)]
    # Scale columns by a common denominator for exact dot products.
    D=math.lcm(*(v.denominator for row in L for v in row),*(v.denominator for v in d))
    A=[[int(v*D) for v in x] for x in L]
    B=[[int(v*D)*k for k,v in zip(x,d)] for x in A]
    for i,x in enumerate(A):
        delta=[R[i][j]-F(sum(a*b for a,b in zip(x,y)),D**3) for j,y in enumerate(B)]
        assert 2*delta[i]>=sum(map(abs,delta))
    # Coordinates of the original, possibly singular, matrix.
    def times(row,M):
        return [sum((x*y for x,y in zip(row,col) if x and y),F(0)) for col in M]
    return [times(times(v,R),N) for v in N]

class P(dict):
    """Polynomials in u,v,t. Keys are triples of powers."""
    def __init__(self,x=0):
        super().__init__(x if isinstance(x,dict) else {(0,0,0):F(x)})
    def __add__(self,o):
        p=P(self)
        for k,v in P(o).items(): p[k]=p.get(k,0)+v
        return p
    __radd__=__add__
    def __mul__(self,o):
        p=P({})
        for (i,j,k),x in self.items():
            if x:
                for (r,s,w),y in P(o).items():
                    h=i+r,j+s,k+w
                    p[h]=p.get(h,0)+x*y
        return p
    __rmul__=__mul__
    def __sub__(self,o):return self+(-1)*o
    def __rsub__(self,o):return o+(-1)*self
    def __truediv__(self,n):return self*F(1,n)
    def __call__(self,*values):
        # Only monomial substitutions are needed.
        ans=P({})
        for k,c in self.items():
            e=tuple(sum(k[i]*values[i][j] for i in range(3)) for j in range(3))
            ans[e]=ans.get(e,0)+c
        return ans

one=(0,0,0)
x,y,z=(1,0,0),(0,1,0),(0,0,1)
u,v,t=[P({index:F(1)}) for index in (x,y,z)]
det=1-u*u-v*v-t*t+2*u*v*t
def poly(seq): return P({(i,0,0):F(c) for i,c in enumerate(seq)})
def form(matrices):
    q0,q1=P(1),t-u*v
    s=P()
    for obj in matrices:
        M=block(obj)
        s+=q0*P({(i,j,0):r for i,row in enumerate(M) for j,r in enumerate(row)})
        q0,q1=q1,2*(t-u*v)*q1-(1-u*u)*(1-v*v)*q0
    return s
def strict(p,a,b,depth=0):
    # Coefficients of (1+w)^n p((a+bw)/(1+w)).
    n=len(p)-1
    h=[F(0)]*(n+1)
    for i,c in enumerate(p):
        for j in range(i+1):
            z=c*math.comb(i,j)*a**(i-j)*b**j
            for k in range(n-i+1):
                h[j+k]+=z*math.comb(n-i,k)
    if min(h)>0:return 1
    assert depth<30
    m=(a+b)/2
    return strict(p,a,m,depth+1)+strict(p,m,b,depth+1)
def minorant(H,a,b,fac=(1,)):
    p=[F(1)]+[F(0)]*len(H)
    for i,c in enumerate(map(F,H)):
        p[i]-=2*c
        p[i+1]+=2*c
    q=[F(0)]*(len(p)-len(fac)+1)
    for i in reversed(range(len(q))):
        q[i]=p[i+len(fac)-1]/fac[-1]
        for j,c in enumerate(fac):p[i+j]-=c*q[i]
    assert not any(p)
    print("positive intervals",strict(q,a,b),end=' ')
    return poly(H)
def sos(polynomial,blocks,a,b=None):
    g=[P(1),u-a,v-a,t-a,1-u,1-v,1-t,det]
    if b!=None:g=[P(1),u-a,b-u,v-a,t-a,1-v,1-t,det,(u-a)*(b-u)]
    assert len(g)==len(blocks)
    for f,obj in zip(g,blocks):
        d=obj['d']
        Z=[e for e in itertools.product(range(d+1),repeat=3) if sum(e)<=d]
        A=block(obj if 'red' in obj else obj['B'])
        assert len(Z)==len(A)
        q=P({})
        for i,row in enumerate(A):
            for j,c in enumerate(row):
                if i>=j and c:
                    e=tuple(a+b for a,b in zip(Z[i],Z[j]))
                    q[e]=q.get(e,0)+(1 if i==j else 2)*c
        polynomial-=f*q
    assert not any(polynomial.values())

def check(file,a,b):
    print(file,flush=True)
    J=json.loads((root/file).read_text())
    e=F(J['e'])
    assert e==F(41,4) if a==-1 else e>F(41,4)
    if b is None:
        assert F(J['cell']['a'])==a
        H=minorant(J['H'],a,1)
        K=form(J['F'])
        K=sum(K(*p) for p in itertools.permutations((x,y,z)))/6
        h=H/3-K(x,x,one)
        sos(h+h(y,x,z)+h(z,x,y)-e/21-5*K-K(one,one,one)/6,J['SOS']['S'],a)
    else:
        assert [F(q) for q in (J['cell'] if a==-1 else [J['cell']['lo'],J['cell']['hi']])]==[a,b]
        h=[minorant(J['H'][i],a,b if i=='A' else 1,f if a==-1 else (1,))
           for i,f in zip('ABC',[(1,1),(0,0,0,0,1),(1,-4,-4,16,16)])]
        p,r=[form(J['F'][i]) for i in 'PR']
        g=lambda k:k(one,x,x)+k(x,one,x)+k(x,x,one)
        A,B,C=h[0]-2*g(p),h[1]-g(p)-g(r),h[2]-2*g(r)
        l,m=[poly(J['psi'][i]) for i in ['Ba','Cb']]
        n,w=(B-l)/4,(C-2*m)/3
        ca,cb,cg=[F(J[i]) for i in ['ca','cb','cg']]
        assert 5*ca+20*cb+10*cg==e+2*sum(p.values())+5*sum(r.values())
        sos(A/5+l(y,x,z)+l(z,x,y)-ca-2*(p+p(x,z,y)+r(y,z,x)),J['SOS']['A'],a,b)
        sos(n+n(y,x,z)+m(z,x,y)-cb-2*(p+r(x,z,y)+r(y,z,x)),J['SOS']['B'],a)
        sos(w+w(y,x,z)+w(z,x,y)-cg-2*(r+r(x,z,y)+r(y,z,x)),J['SOS']['G'],a)
    print("gap",e-F(41,4),"OK",flush=True)
if __name__=='__main__':
    check('cert_case1_riesz2.json',F(-9,10),None)
    check('cert_cap_riesz2_D12.json',F(-1),F(-99,100))
    ends=[99,98,96,94,93,90]
    for l,h in zip(ends,ends[1:]):
        check(f'cert_slab_{l}_{h}_riesz2.json',F(-l,100),F(-h,100))
    print('PASS')
