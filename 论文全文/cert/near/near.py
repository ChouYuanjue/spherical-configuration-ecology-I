"""Near-optimal spherical codes. Python 3.10+ and SymPy.
Read in order: fixed-point arithmetic, contact ranks, scalar root isolation,
seven-point cubic, eight-point edge and square, logarithmic Hessian.
"""
if not __debug__: raise RuntimeError("Assertions are required; omit -O.")
from fractions import Fraction as F
from math import isqrt, factorial
from functools import lru_cache
S=1<<60

def dn(a,b): assert b>0; return a//b
def up(a,b): return -dn(-a,b)
class I:
    __slots__=('l','h')
    def __init__(self,x=0,y=None):
        if y is not None: self.l,self.h=x,y
        elif isinstance(x,I): self.l,self.h=x.l,x.h
        else:
            x=F(x); self.l=dn(x.numerator*S,x.denominator); self.h=up(x.numerator*S,x.denominator)
        assert self.l<=self.h
    def __add__(a,b): b=I(b); return I(a.l+b.l,a.h+b.h)
    __radd__=__add__
    def __neg__(a): return I(-a.h,-a.l)
    def __sub__(a,b): return a+-I(b)
    def __rsub__(a,b): return I(b)+-a
    def __mul__(a,b):
        b=I(b);p=[a.l*b.l,a.l*b.h,a.h*b.l,a.h*b.h];return I(dn(min(p),S),up(max(p),S))
    __rmul__=__mul__
    def inv(a):
        assert a.l>0
        return I(dn(S*S,a.h),up(S*S,a.l))
    def __truediv__(a,b):return a*I(b).inv()
    def __rtruediv__(a,b):return I(b)*a.inv()
    def sqrt(a):
        assert a.l>=0;l=isqrt(a.l*S);h=isqrt(a.h*S);return I(l,h+(h*h<a.h*S))
    def sq(a):
        lo=max(0,a.l,-a.h);hi=max(abs(a.l),abs(a.h));return I(dn(lo*lo,S),up(hi*hi,S))
    def mid(a):v=(a.l+a.h)//2;return I(v,v)
    def __repr__(a):return f'[{a.l/S:.12g},{a.h/S:.12g}]'

# For 0<=y<=1, sum from j=25 onward y^j/j! <=2/25! < 2^-60.
assert 2*S<factorial(25)
@lru_cache(maxsize=200000)
def exp_point(x):
    if x<0:return exp_point(-x).inv()
    k=0
    while x>(S<<k)//2:k+=1
    yl=dn(x,1<<k);yh=up(x,1<<k);assert 0<=yl<=yh<=S
    tl=th=vl=vh=S
    for j in range(1,25):
        tl=dn(tl*yl,j*S);th=up(th*yh,j*S);vl+=tl;vh+=th
    vh+=1
    for j in range(k):vl,vh=dn(vl*vl,S),up(vh*vh,S)
    return I(vl,vh)

def exp(a):return I(exp_point(a.l).l,exp_point(a.h).h)


# Exact interval sign inputs.  All endpoints are rational.
def box(lo,hi): return I(I(lo).l,I(hi).h)
def pos(a): return a.l>0
def neg(a): return a.h<0
def inside(x,a,b):
    assert pos(x-I(F(a))) and neg(x-I(F(b))),(x,a,b)

sqrt2=I(2).sqrt();sqrt3=I(3).sqrt()
q8=1/(1+2*sqrt2); h8=q8.sqrt();r8=(1-q8).sqrt();K8=1+1/sqrt2
c8=K8*h8;k8=(1-q8)/sqrt2
# a7 is the unique root of the cubic in this rational isolating interval.
al,ah=F('0.21013831273060308'),F('0.21013831273060309')
P=lambda a:3*a**3-9*a*a-3*a+1
assert P(al)>0>P(ah) and F(1,5)<al<ah<F(1,4)
a7=box(al,ah); b7=(1-5*a7.sq())/(1+3*a7.sq());r7=(1-a7.sq()).sqrt();R7=(1-b7.sq()).sqrt()
p7=b7+a7*R7/(2*r7);q7=a7+b7*r7/(2*R7);k7=sqrt3*r7*R7/2
cos8=[I(1),1/sqrt2,I(0),-1/sqrt2,I(-1),-1/sqrt2,I(0),1/sqrt2]
sin8=[I(0),1/sqrt2,I(1),1/sqrt2,I(0),-1/sqrt2,I(-1),-1/sqrt2]
cos6=[I(1),I(F(1,2)),I(F(-1,2)),I(-1),I(F(-1,2)),I(F(1,2))]
sin6=[I(0),sqrt3/2,sqrt3/2,I(0),-sqrt3/2,-sqrt3/2]

def edge_jet(zi,zj,ri,rj,vi,vj,di,dj,co,si):
    # Along affine height and azimuth coordinates.  Both radii positive.
    ri1=-zi*vi/ri;rj1=-zj*vj/rj
    ri2=-vi.sq()/(ri.sq()*ri);rj2=-vj.sq()/(rj.sq()*rj)
    d=dj-di
    t=zi*zj+ri*rj*co
    t1=vi*zj+zi*vj+(ri1*rj+ri*rj1)*co-ri*rj*si*d
    t2=2*vi*vj+(ri2*rj+2*ri1*rj1+ri*rj2)*co-2*(ri1*rj+ri*rj1)*si*d-ri*rj*co*d.sq()
    return t,t1,t2

def eight_jet(kind):
    if kind=='height': w=[cos8[(2*j)%8] for j in range(8)]; ang=[I(0)]*8
    elif kind=='twist': w=[I(0)]*8;ang=[I(F(-(-1)**j,2)) for j in range(8)]
    elif kind=='odd': w=cos8;ang=[h8/(1-q8)*x for x in sin8]
    else: raise ValueError(kind)
    z=[(-1)**j*h8 for j in range(8)];v=[(-1)**j*w[j] for j in range(8)]
    jets=[]
    for i in range(8):
        for j in range(i+1,8):
            d=j-i
            t,t1,t2=edge_jet(z[i],z[j],r8,r8,v[i],v[j],ang[i],ang[j],cos8[d],sin8[d])
            # t values can be replaced by the exact contact orbit expressions.
            ds=min(d,8-d)
            t=[None,q8,q8,-3*q8,2*q8-1][ds]
            jets.append((t,t1,t2,ds==2))
    return jets
J8={k:eight_jet(k) for k in ('height','twist','odd')}

def eight_signs(s):
    g=lambda t:exp(s*t)
    beta=g(q8)/sqrt2+(1-1/sqrt2)*g(-3*q8)-g(2*q8-1)
    def H(k):return sum(s*g(t)*t1.sq()+(g(t)+(beta if active else I(0)))*t2 for t,t1,t2,active in J8[k])
    alpha,gamma,odd=[H(k) for k in ('height','twist','odd')]
    slope=alpha/c8.sq()+gamma/k8.sq()
    return beta,alpha,odd,gamma,slope

# Seven-point tangent direction on the first-order face; upper azimuth (0,1,-1).
au=[I(0),I(1),I(-1)]
av=[(au[j]+au[(j+1)%3])/2 for j in range(3)]
v=[k7/(2*q7)*(au[j]-au[(j+1)%3]) for j in range(3)]
z=[a7]*3+[-b7]*3;rad=[r7]*3+[R7]*3
vel=[I(0)]*3+[-x for x in v];ang=au+av;ph=[0,2,4,1,3,5]
J7=[]
for i in range(6):
    for j in range(i+1,6):
        d=(ph[j]-ph[i])%6
        t,t1,t2=edge_jet(z[i],z[j],rad[i],rad[j],vel[i],vel[j],ang[i],ang[j],cos6[d],sin6[d])
        active=(i<3<=j and d in (1,5))
        if active or i>=3: t=a7
        J7.append((t,t1,t2,active))
# pole terms: t=z_i, t'=vel_i, t''=0; upper contacts have zero directional derivative.
for i in range(6): J7.append((z[i],vel[i],I(0),False))

# Exact linear contact rank checks over Q(sqrt(2)); variables (w_0,...,w_7,p_0,...,p_7).
import sympy as sp
from sympy.polys.matrices import DomainMatrix
rt=sp.sqrt(2);field=sp.QQ.algebraic_field(rt)
def rank(rows):return DomainMatrix.from_Matrix(sp.Matrix(rows)).convert_to(field).rank()
def row(j,d):
    k=(j+d)%8;v=[sp.S(0)]*16
    if d==2: v[j]=v[k]=1;v[8+j]=1;v[8+k]=-1
    elif d==1: v[j]=v[k]=-(1+1/rt);v[8+j]=1/rt;v[8+k]=-1/rt
    return v
A=[row(j,2) for j in range(8)]; C=[row(j,1) for j in range(8)]
for j in range(4):assert rank(A+[C[j],C[j+4]])==10
print('active ranks 8, 10 PASS')


assert rank(A)==8 and rank(A+C)==13
assert rank(A+[C[j] for j in (1,2,3,5,6,7)])==13
assert rank(A+[C[j] for j in (1,2,5,6)])==12
# The odd nullspace has dimension 4 before rotations; the centroid kills precisely the two rotations.
O=sp.zeros(16,8)
for j in range(4):
    O[j,j]=O[8+j,4+j]=1;O[j+4,j]=O[12+j,4+j]=-1
assert rank((sp.Matrix(A)*O).tolist())==4
cs=[1,1/rt,0,-1/rt,-1,-1/rt,0,1/rt];sn=[0,1/rt,1,1/rt,0,-1/rt,-1,-1/rt]
cent=[[-x for x in cs]+[-x for x in sn],[-x for x in sn]+cs]
assert rank((sp.Matrix(A+cent)*O).tolist())==6
print('eight exact ranks: A=8, A+C=13, A+six selected C=13; A+four selected C=12; odd A=4, odd A+centroid=6')

# Normalized functions e^{-m s} times the original linear spectral functionals.
def scalar_function(ts, aa,bb):
    ds=[I(0)]+[x-ts[0] for x in ts[1:]]
    def ev(s,deriv=False):
        v=I(0)
        for d,a,b in zip(ds,aa,bb):
            p=a*s+b
            if deriv:p=a+d*p
            v+=p*exp(d*s)
        return v
    return ev,ds

def cover(name,fn,lo,hi,sign=1,deriv=False):
    stack=[(F(lo),F(hi),0)];leaves=0;minlo=None;depth=0
    while stack:
        l,h,d=stack.pop();v=sign*fn(box(l,h),deriv)
        if pos(v):
            leaves+=1;depth=max(depth,d);minlo=v.l if minlo is None else min(minlo,v.l)
        else:
            assert d<40,(name,l,h,v)
            mid=(l+h)/2;stack.extend([(l,mid,d+1),(mid,h,d+1)])
    print(name, 'leaves',leaves,'depth',depth,'lower',float(F(minlo,S)))

# Seven point: grouped jet coefficients; identify classes using disjoint exact intervals.
u=(3*a7.sq()-1)/2; d=-a7*b7-r7*R7; ts=[a7,u,-b7,d]
Da=[1-2*p7,3*a7,I(0),-b7+a7*R7/r7]
Db=[3*b7-2*q7,I(0),I(-1),-a7+b7*r7/R7]
BC=[x/(2*q7) for x in Db];BA=[2*p7*x-y for x,y in zip(BC,Da)]
AA=[I(0)]*4;BB=[I(0)]*4;act=I(0)
for t,t1,t2,active in J7:
    hits=[j for j,x in enumerate(ts) if max(x.l,t.l)<=min(x.h,t.h)]
    assert len(hits)==1
    j=hits[0];AA[j]+=t1.sq();BB[j]+=t2
    if active:act+=t2
BB=[x+act*y for x,y in zip(BB,BC)]
for name,coef in [('7 beta_A',BA),('7 beta_C',BC)]:
    fn,ds=scalar_function(ts,[I(0)]*4,coef);cover(name,fn,0,8)
    # For s>=8, drop positive terms other than leading; bound negative terms by their size at 8.
    low=coef[0]
    for b,d in zip(coef[1:],ds[1:]):
        if b.l<0:low+=I(b.l,0)*exp(d*I(8))
    assert pos(low);print(name,'tail lower',low)

def one_root(name,ts,aa,bb,lo,hi,zero=False):
    fn,ds=scalar_function(ts,aa,bb)
    lo,hi=F(lo),F(hi)
    start=F(0)
    if zero:
        # analytic F(0)=0, strict negative derivative near zero.
        cover(name+' near zero derivative',fn,0,F(1,100),-1,True);start=F(1,100)
    cover(name+' negative',fn,start,lo,-1)
    cover(name+' derivative on root bracket',fn,lo,hi,1,True)
    cover(name+' positive',fn,hi,8)
    assert neg(fn(I(lo))) and pos(fn(I(hi)))
    for a,b in zip(aa,bb):assert a.l>=0 and pos(a*8+b)
    print(name,'unique positive root in',str(lo),str(hi),'tail positive by coefficient signs')

one_root('7 curvature',ts,AA,BB,'3.6015637','3.6015639')
# Eight exact coefficients from Q(sqrt(2)); can reproduce using edge jets.
r=sqrt2; q=q8;ts=[q,-3*q,2*q-1]
a=[(20+16*r)/7,(-44+32*r)/7,(-32+64*r)/7]
b=[-10-8*r,-6+8*r,I(16)]
aS=[I(16),144-96*r,192-128*r];bS=[-32-8*r,192-120*r,-160+128*r]

# Evaluate squared first derivatives and second derivatives over Q(sqrt(2)).
# dz_i=(-1)^i*w_i, dphi_i=h*p_i/(1-q). t'=h*T. The twist
# direction p_i=-(-1)^i/2 has to be rescaled by (1-q)/h.
q0=1/(1+2*rt)
R=1-q0
def exact8(w,p,scale2):
    a=[sp.S(0)]*3
    b=[sp.S(0)]*3
    corr=0
    for i in range(8):
        for j in range(i+1,8):
            k=min(j-i,8+i-j)
            idx=[None,0,0,1,2][k]
            C,Z=cs[j-i],sn[j-i]
            eps=(-1)**(j-i)
            m,n=w[i],w[j]
            v=p[j]-p[i]
            T=(eps-C)*(m+n)-Z*v
            d2=2*eps*m*n+C*(-m*m-n*n+2*q0*m*n)/R+2*q0*(m+n)*Z*v/R-C*q0*v*v/R
            a[idx]+=q0*T*T*scale2
            b[idx]+=d2*scale2
            if k==2:corr+=d2*scale2
    b=[x+y*corr for x,y in zip(b,[1/rt,1-1/rt,-1])]
    return a,b

zero=[sp.S(0)]*8
aa,ab=exact8([cs[2*i%8] for i in range(8)],zero,1)
ga,gb=exact8(zero,[-sp.S((-1)**j)/2 for j in range(8)],R**2/q0)
oa,ob=exact8(cs,sn,1)
def match(A,B):
    assert len(A)==len(B) and all(sp.simplify(x-y)==0 for x,y in zip(A,B))
match(oa,[(32+48*rt)/7,(-96+80*rt)/7,0])
match(ob,[0,16*rt,0])
match(ga,[4*R**2,4*R**2,0])
match(gb,[-2*R**2/q0,2*R**2/q0,0])
match(aa,[(20+16*rt)/7,(-44+32*rt)/7,(-32+64*rt)/7])
match(ab,[-10-8*rt,-6+8*rt,16])
def slope(x,y):return [i/(q0*(1+1/rt)**2)+2*j/R**2 for i,j in zip(x,y)]
match(slope(aa,ga),[16,144-96*rt,192-128*rt])
match(slope(ab,gb),[-32-8*rt,192-120*rt,-160+128*rt])
print("All exact quadratic coefficients checked")
one_root('8 slope',ts,aS,bS,'1.4344626','1.4344628',True)
one_root('8 alpha',ts,a,b,'2.4421840','2.4421842',True)
class D:
    def __init__(self,x=0,d=0):
        if isinstance(x,D): self.x,self.d=x.x,x.d
        else:self.x,self.d=I(x),I(d)
    def __add__(a,b):b=D(b);return D(a.x+b.x,a.d+b.d)
    __radd__=__add__
    def __neg__(a):return D(-a.x,-a.d)
    def __sub__(a,b):return a+-D(b)
    def __rsub__(a,b):return D(b)+-a
    def __mul__(a,b):b=D(b);return D(a.x*b.x,a.d*b.x+a.x*b.d)
    __rmul__=__mul__
    def __truediv__(a,b):b=D(b);return D(a.x/b.x,(a.d*b.x-a.x*b.d)/b.x.sq())
    def __rtruediv__(a,b):return D(b)/a
    def sqrt(a):x=a.x.sqrt();return D(x,a.d/(2*x))
    def __repr__(a):return f'({a.x},{a.d})'
# exact v jets with dual coefficients
class Q:
    def __init__(self,x=0):
        if isinstance(x,Q):self.c=x.c[:]
        elif isinstance(x,list):self.c=[D(t) for t in x]
        else:self.c=[D(x)]+[D(0)]*3
    def __add__(a,b):b=Q(b);return Q([x+y for x,y in zip(a.c,b.c)])
    __radd__=__add__
    def __neg__(a):return Q([-x for x in a.c])
    def __sub__(a,b):return a+-Q(b)
    def __rsub__(a,b):return Q(b)+-a
    def __mul__(a,b):b=Q(b);return Q([sum(a.c[k]*b.c[n-k] for k in range(n+1)) for n in range(4)])
    __rmul__=__mul__
    def inv(a):
        b=[1/a.c[0]]
        for n in range(1,4):b.append(-sum(a.c[k]*b[n-k] for k in range(1,n+1))/a.c[0])
        return Q(b)
    def __truediv__(a,b):return a*Q(b).inv()
    def __rtruediv__(a,b):return Q(b)*a.inv()
    def sqrt(a):
        b=[a.c[0].sqrt()]
        for n in range(1,4):b.append((a.c[n]-sum(b[k]*b[n-k] for k in range(1,n)))/(2*b[0]))
        return Q(b)
    def sq(a):return a*a

def cosjet(co,si,k):
    return Q([I(co),-I(si)*k,-I(co)*k*k/2,I(si)*k*k*k/6])
def edges7(M):
    M=Q(M);r=(1-M.sq()).sqrt();k=[I(2),I(-1),I(-1)]
    c=[cosjet(F(1,2),sqrt3/2,kj/2) for kj in k]
    b=[(r.sq()*cc.sq()-M.sq())/(r.sq()*cc.sq()+M.sq()) for cc in c];R=[(1-x.sq()).sqrt() for x in b]
    edges=[M]*9+[-bj for bj in b];B=[]
    for j in range(3):
        l=(j+1)%3;h=(j+2)%3
        bj=b[j]*b[l]-R[j]*R[l]*c[h];B.append((h,bj))
        edges += [M.sq()+r.sq()*cosjet(F(-1,2),sqrt3/2,k[j]),bj,-M*b[j]+r*R[j]*cosjet(-1,0,k[j]/2+k[l])]
    return edges,B
T=[a7,(3*a7.sq()-1)/2,-b7,-a7*b7-r7*R7]
E,B=edges7(D(a7,1));
b0=[b for h,b in B if h==0][0]
L=(1-b0.c[0].d)/(b0.c[1].x/2)
assert pos(L) and pos(b0.c[1].x)
print('vertex scale L',L)
c2=[[I(0)]*3 for _ in T];c3=[[I(0)]*3 for _ in T];c2m=[[I(0)]*3 for _ in T]
for j in E:
    t,t1,t2,t3=j.c
    hits=[i for i,x in enumerate(T) if max(x.l,t.x.l)<=min(x.h,t.x.h)];assert len(hits)==1;i=hits[0]
    for dest,p in [(c2,[t2.x,t1.x.sq()/2,I(0)]),(c3,[t3.x,t1.x*t2.x,t1.x.sq()*t1.x/6]),(c2m,[t2.d,t1.x*t1.d+t.d*t2.x,t.d*t1.x.sq()/2])]:
        dest[i]=[a+b for a,b in zip(dest[i],p)]
fn=lambda cs,s:sum((a+b*s+c*s*s)*exp((t-T[0])*s) for t,(a,b,c) in zip(T,cs))
gap=[[a-L*b for a,b in zip(row1,row2)] for row1,row2 in zip(c2m,c3)]
ineq=[[a-3*b for a,b in zip(row1,row2)] for row1,row2 in zip(c3,c2)]
# Strictly positive e^{-m s}(c3-3*c2) on [0,16].
stack=[(F(0),F(16),0)];count=0;minlo=None;depth=0
while stack:
    lo,hi,k=stack.pop();v=fn(ineq,box(lo,hi))
    if pos(v):
        count+=1;depth=max(depth,k);minlo=v.l if minlo is None else min(minlo,v.l)
    else:
        assert k<24,(lo,hi,v)
        mid=(lo+hi)/2;stack.extend([(lo,mid,k+1),(mid,hi,k+1)])
print('finite cubic-minus-3quadratic leaves',count,'depth',depth,'min lower',F(minlo,S))
# For s>=16, leading polynomial increasing, while s^j exp(-gap*s) decreases j<=2.
R=I(16);a,b,c=ineq[0];assert pos(c) and pos(b+2*c*R)
low=a+b*R+c*R.sq()
for t,row in zip(T[1:],ineq[1:]):
    d=T[0]-t;assert pos(d*R-2)
    # lower bound negative terms only, termwise monotone from 16
    for j,p in enumerate(row):
        low+=I(min(p.l,0),min(p.l,0))*(R if j==1 else R.sq() if j==2 else I(1))*exp(-d*R)
assert pos(low);print('tail lower',low)
# exact fixed pure critical sign at root from the isolated simple root; check independence with wide root bracket
sstar=box(F('3.6015637'),F('3.6015639'));G=fn(gap,sstar)
inside(G,"15.24681","15.24685");print('pure critical normalized vertex-center coefficient',G)
# exact mixed critical soft spectrum: use two normalized exponentials; unnormalize the weights
sl=I(F(1,10));sh=I(20);Qlo=fn(c2,sl);Qhi=fn(c2,sh)
assert neg(Qlo) and pos(Qhi)
W=-Qlo/Qhi;w=W*exp(T[0]*(sl-sh))
Gm=fn(gap,sl)+W*fn(gap,sh)
assert neg(Gm+I(F("97.8574")));print('mixed critical high weight',w,'normalized vertex-center coefficient',Gm)
N=4
class J:
    def __init__(self,x=0):
        if isinstance(x,J): self.c=x.c[:]
        elif isinstance(x,list):self.c=x
        else:self.c=[I(x)]+[I(0)]*N
    def __add__(a,b):b=J(b);return J([x+y for x,y in zip(a.c,b.c)])
    __radd__=__add__
    def __neg__(a):return J([-x for x in a.c])
    def __sub__(a,b):return a+-J(b)
    def __rsub__(a,b):return J(b)+-a
    def __mul__(a,b):b=J(b);return J([sum(a.c[k]*b.c[n-k] for k in range(n+1)) for n in range(N+1)])
    __rmul__=__mul__
    def inv(a):
        b=[1/a.c[0]]
        for n in range(1,N+1):b.append(-sum(a.c[k]*b[n-k] for k in range(1,n+1))/a.c[0])
        return J(b)
    def __truediv__(a,b):return a*J(b).inv()
    def __rtruediv__(a,b):return J(b)*a.inv()
    def sqrt(a):
        b=[a.c[0].sqrt()]
        for n in range(1,N+1):b.append((a.c[n]-sum(b[k]*b[n-k] for k in range(1,n)))/(2*b[0]))
        return J(b)
    def exp(a):
        b=[exp(a.c[0])]
        for n in range(1,N+1):b.append(sum(k*a.c[k]*b[n-k] for k in range(1,n+1))/n)
        return J(b)
    def sq(a):return a*a

def coeff(M,s):
    M=J(M);s=J(s);u=J([I(0),I(1),I(0),I(0),I(0)])
    b=M.sqrt()*u.exp();e=M.sqrt()*(-u).exp()
    W=b.sq()+e.sq();k=M*(b+e)/(1+M);d=(k.sq()+1-W).sqrt()-k;a=M/d
    r=lambda x:(1-x.sq()).sqrt()
    sn=(M+d*b)/(r(d)*r(b));co=(M+d*e)/(r(d)*r(e))
    g=lambda t:(s*t).exp()/s
    E=sum(g(2*x.sq()-1) for x in (a,d,b,e))+8*g(M)
    for x,y,C in [(a,b,co),(a,e,sn),(d,b,sn),(d,e,co)]:
        E+=2*(g(-x*y+r(x)*r(y)*C)+g(-x*y-r(x)*r(y)*C))
    assert E.c[1].l<=0<=E.c[1].h and E.c[3].l<=0<=E.c[3].h
    return E.c[2],E.c[4]

L2,L4=coeff(q8,I(F(1,10)));U2,U4=coeff(q8,I(20))
assert neg(L2) and pos(U2) and pos(L4) and pos(U4)
w=-L2/U2
print('soft low (quadratic, quartic)',L2,L4)
print('soft high (quadratic, quartic)',U2,U4)
print('critical high weight',w,'mixed quartic',L4+w*U4)
assert pos(L4+w*U4-I(F('0.59745')))
# Check alpha is negative at this mixture (and hence both cross constraints are driven to their bounds).
alow=eight_signs(I(F(1,10)))[1];ahigh=eight_signs(I(20))[1]
print('mixed alpha',alow+w*ahigh)
assert neg(alow+w*ahigh+I(F("0.14286")))
# One-atom transition has strictly negative quartic.
S0=box(F('1.4344626'),F('1.4344628'));C2,C4=coeff(q8,S0)
print('single-atom critical quartic',C4);inside(C4,"-3.77725","-3.77723")
inside(L2,"-0.035411","-0.035410")
inside(L4,"0.35606","0.35607")
inside(U2,"5107.71","5107.72")
inside(U4,"34818.29","34818.30")

def edges8(M):
    M=Q(M);a=M.sqrt()*Q([1,1,F(1,2),F(1,6)]);d=M.sqrt()*Q([1,-1,F(1,2),F(-1,6)]);b=e=M.sqrt()
    r=lambda x:(1-x.sq()).sqrt()
    E=[2*x.sq()-1 for x in (a,d,b,e)]+[M]*8
    for x,y in [(a,b),(a,e),(d,b),(d,e)]:
        p=-x*y;w=r(x)*r(y)*Q(1/sqrt2)
        E.extend([p+w,p+w,p-w,p-w])
    return E
T=[q8,-3*q8,2*q8-1];E=edges8(D(q8,1))
c2=[[I(0)]*3 for _ in T];c2m=[[I(0)]*3 for _ in T]
for j in E:
    t,t1,t2,t3=j.c
    hits=[i for i,x in enumerate(T) if max(x.l,t.x.l)<=min(x.h,t.x.h)];assert len(hits)==1;i=hits[0]
    for dest,p in [(c2,[t2.x,t1.x.sq()/2,I(0)]),(c2m,[t2.d,t1.x*t1.d+t.d*t2.x,t.d*t1.x.sq()/2])]:
        dest[i]=[a+b for a,b in zip(dest[i],p)]
fn=lambda cs,s:sum((a+b*s+c*s*s)*exp((t-T[0])*s) for t,(a,b,c) in zip(T,cs))
sstar=box(F('2.4421840'),F('2.4421842'))
def df(cs,s):
    return sum((b+2*c*s+t*(a+b*s+c*s*s))*exp((t-T[0])*s) for t,(a,b,c) in zip(T,cs))
AM=fn(c2m,sstar);As=df(c2,sstar)
assert pos(AM) and pos(As)
inside(-AM/As,"-44.9790","-44.9789")
print('normalized cap derivative A_M',AM,'normalized derivative A_s',As,'critical shift -A_M/A_s',-AM/As)
# Mixed critical sign of A_M can reverse, despite identical alpha=0.
sl=I(F('0.1'));sh=I(50);W=-fn(c2,sl)/fn(c2,sh)
assert pos(W) and neg(fn(c2m,sl)+W*fn(c2m,sh))
print('mixed critical derivative',fn(c2m,sl)+W*fn(c2m,sh),'high soft weight',W*exp(q8*(sl-sh)))
shift=I(0)
def en8(M,s,u,v,tw):
    M=J(M);s=J(s);r=lambda x:(1-x.sq()).sqrt()
    a=M.sqrt()*u.exp();d=M.sqrt()*(-u).exp();b=M.sqrt()*v.exp();e=M.sqrt()*(-v).exp()
    # theta=pi/4+tw; tw order 2 (or 1 if only twist)
    co=(1-tw-tw.sq()/2+tw.sq()*tw/6+tw.sq().sq()/24)/J(sqrt2)
    sn=(1+tw-tw.sq()/2-tw.sq()*tw/6+tw.sq().sq()/24)/J(sqrt2)
    g=lambda t:(s*(t-J(shift))).exp()/s
    E=sum(g(2*x.sq()-1) for x in (a,d,b,e))+8*g(M)
    for x,y,C in [(a,b,co),(a,e,sn),(d,b,sn),(d,e,co)]:E+=2*(g(-x*y+r(x)*r(y)*C)+g(-x*y-r(x)*r(y)*C))
    return E.c
v=J([I(0),I(1),I(0),I(0),I(0)]);zero=J(0)
def quartic(s):
    A=en8(q8,s,v,zero,zero);P=en8(q8,s,v,v,zero);T=en8(q8,s,zero,zero,v)
    plus=en8(q8,s,v,v,v.sq());minus=en8(q8,s,v,v,-v.sq())
    U=A[4];V=P[4]-2*U;D=T[2];C=(plus[4]-minus[4])/2
    ve=V-C.sq()/(4*D)
    a=(2*U+ve)/16;b=(12*U-2*ve)/16
    return A[2],U,V,D,C,ve,a,b
sstar=box(F("2.4421840"),F("2.4421842"))
A,U,V,Dtw,C,ve,a,b=quartic(sstar)
assert A.l<=0<=A.h
assert pos(Dtw) and pos(U) and neg(a) and pos(b) and pos(2*a+b)
inside(a,"-0.78840","-0.78838")
inside(b,"7.11667","7.11669")
print('pure critical quartic raw U,V,Dtw,C',U,V,Dtw,C)
print('reduced quartic a,b',a,b,'2a+b',2*a+b)

shift=q8
lo=quartic(I(F(1,10)));mid=quartic(I(5));hi=quartic(I(200))
assert neg(lo[0]) and pos(mid[0]) and pos(hi[0])
for fraction,sign in [(F(1,20),1),(F(1,5),-1)]:
    p=I(fraction);wm=(1-p)*(-lo[0])/mid[0];wh=p*(-lo[0])/hi[0]
    A,U,V,D,C=[l+wm*m+wh*h for l,m,h in zip(lo[:5],mid[:5],hi[:5])]
    assert A.l<=0<=A.h and pos(wm) and pos(wh) and pos(D)
    ve=V-C.sq()/(4*D);a=(2*U+ve)/16;b=(12*U-2*ve)/16
    assert pos(a) and pos(2*a+b) and pos(sign*(b-2*a))
    print('cancellation fraction',fraction,'normalized weights (1,wm,wh)',wm,wh)
    print('A',A,'D',D,'a',a,'b',b,'b-2a',b-2*a,'b+2a',b+2*a)
    # Signs needed for local strict minimizers at selected l.
    if sign==1:
        inside(a,"0.34198","0.34199")
        inside(b,"1.11095","1.11096")
        # l=-a gives axis P=1/2,Q=0; l=-b-a gives edge P=1,Q=1/2
        assert pos(b/2-a)
        print('strict representative l axis',-a,'edge',-b-a)
    else:
        inside(a,"1.28404","1.28405")
        inside(b,"2.36729","2.36730")
        print('strict representative l diagonal',-(2*a+b)/2)


# Logarithmic energy -log(1-t), strict Hessian on dz0=dz2=dphi0=0.
def log_check():
    Q0=(2*I(58).sqrt()-13)/7
    h=Q0.sqrt()
    r=(1-Q0).sqrt()
    z=[(-1)**i*h for i in range(8)]
    basis=[i for i in range(16) if i not in (0,2,8)]
    def form(i,j=None):
        w=[I(int(k==i)+int(k==j)) for k in range(16)]
        H=I(0)
        for a in range(8):
            for b in range(a+1,8):
                t,d,e=edge_jet(z[a],z[b],r,r,w[a],w[b],w[a+8],w[b+8],cos8[b-a],sin8[b-a])
                H+=e/(1-t)+(d/(1-t)).sq()
        return H
    diag=[form(i) for i in basis]
    H=[[I(0) for j in basis] for i in basis]
    for i,a in enumerate(basis):
        H[i][i]=diag[i]
        for j in range(i):
            H[i][j]=H[j][i]=(form(a,basis[j])-diag[i]-diag[j])/2
    pivots=[]
    for k in range(len(basis)):
        pivots.append(H[k][k])
        assert pos(H[k][k])
        for i in range(k+1,len(basis)):
            for j in range(k+1,len(basis)):
                H[i][j]-=H[i][k]*H[k][j]/H[k][k]
    inside(pivots[-1],"0.33460","0.33462")
    assert all(pos(x-pivots[-1]) for x in pivots[:-1])
    print('logarithmic pivots' ,pivots)
log_check()
print("PASS")
