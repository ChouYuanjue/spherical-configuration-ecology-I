'''Rigorous stop-loss-square comparison. Standard library only.'''
from interval112 import I,F,S,sq
from collections import Counter
class Jet:
    # (value, first derivative, second derivative)
    def __init__(self,v,d=0,h=0):
        if isinstance(v,Jet): self.v,self.d,self.h=v.v,v.d,v.h
        else: self.v,self.d,self.h=I(v),I(d),I(h)
    def __add__(a,b):
        b=Jet(b);return Jet(a.v+b.v,a.d+b.d,a.h+b.h)
    __radd__=__add__
    def __neg__(a):return Jet(-a.v,-a.d,-a.h)
    def __sub__(a,b):return a+-Jet(b)
    def __rsub__(a,b):return Jet(b)+-a
    def __mul__(a,b):
        b=Jet(b);return Jet(a.v*b.v,a.d*b.v+a.v*b.d,a.h*b.v+2*a.d*b.d+a.v*b.h)
    __rmul__=__mul__
    def inv(a):
        v=a.v.inv(); return Jet(v,-a.d*v*v,2*a.d*a.d*v*v*v-a.h*v*v)
    def __truediv__(a,b):return a*Jet(b).inv()
    def __rtruediv__(a,b):return Jet(b)*a.inv()
    def sqrt(a):
        v=a.v.sqrt(); return Jet(v,a.d/(2*v),a.h/(2*v)-a.d*a.d/(4*v*v*v))

def shells(t,jet=False):
    if jet:t=Jet(t,1)
    c=(1-t*t)/(1+t*t); s=2*t/(1+t*t)
    cs=[-c,(c+I(3).sqrt()*s)/2,(c-I(3).sqrt()*s)/2] if not jet else [-c,(c+s*I(3).sqrt())/2,(c-s*I(3).sqrt())/2]
    ss=[-s,(s-c*I(3).sqrt())/2,(s+c*I(3).sqrt())/2]
    p=[((a*I(14).sqrt()-1)/6,b*I(7).sqrt()/3) for a,b in zip(cs,ss)]
    z=[(1-x*x-y*y).sqrt() for x,y in p]
    out=[]
    for i,(x,y) in enumerate(p):out.extend([(x,2),(2*(x*x+y*y)-1,1)])
    for i in range(3):
        for j in range(i):
            a=p[i][0]*p[j][0]+p[i][1]*p[j][1];b=z[i]*z[j]
            out.extend([(a+b,2),(a-b,2)])
    return out

def bounds(a):return F(a.lo,S),F(a.hi,S)
ref=shells(I(0)); cutoff=F(-9,10); t0=F(1,50)
refmax=max(F(a.hi,S) for a,w in ref)
# Small-t region: bottom tail: unique reference minimum shell (index 11), all others > -0.9.
# All comparisons use exact interval bounds. Prove derivative sign by integrating positive second derivative.
def tail_small(l,r):
    sh=shells(I(l,r),True)
    assert sh[11][0].h.lo>0 and sh[0][0].h.lo>0
    assert all(x.v.lo> I(F(-3,5)).hi for i,(x,w) in enumerate(sh) if i not in (0,11))
    # evenness of shell 11 follows by interchange p1 and p2 under t->-t.
    return sh

def small_one(l,r):
    sh=tail_small(l,r); todo=[(F(-3,5),refmax,0)];n=0
    while todo:
        a,b,d=todo.pop();n+=1;u=I(a,b);acc=0
        for x,w in sh:
            if x.v.hi<=u.lo:continue
            dval=x.v-u
            # active interval, (x-u)>0. x'²+(x-u)x''.
            v=sq(x.d)+I(max(0,dval.lo),max(0,dval.hi),True)*x.h
            if x.v.lo<=u.hi:acc+=w*min(0,v.lo)
            else:acc+=w*v.lo
        if acc>=0:continue
        if d>=24:raise RuntimeError(('small undecided',a,b,acc/S))
        m=(a+b)/2;todo.extend([(a,m,d+1),(m,b,d+1)])
    return n

def small_test():
    return sum(small_one(t0*i/20,t0*(i+1)/20) for i in range(20))

def min_poly_diff(low,high,a,b):
    # low and high are multisets with integer weights. Exact minimum of
    # sum (low-u)_+^2 - sum (high-u)_+^2 over [a,b].
    pts=sorted(set([a,b]+[v for v,w in low+high if a<v<b]))
    for l,r in zip(pts,pts[1:]):
        active=[(v,w) for v,w in low if v>=r]+[(v,-w) for v,w in high if v>=r]
        A=sum(w for v,w in active);B=sum(-2*w*v for v,w in active);C=sum(w*v*v for v,w in active)
        if A*l*l+B*l+C<0 or A*r*r+B*r+C<0:return False
        if A>0 and 2*A*l<-B<2*A*r and 4*A*C-B*B<0:return False
    return True

def far_test(limit=30000):
    todo=[(t0,F(578,1000),0)];n=0;dep=0;leaves=0
    high=[(x.hi,w) for x,w in ref];refmin=ref[11][0].hi; cut=I(cutoff).lo; mx=max(v for v,w in high)
    while todo:
        a,b,d=todo.pop();n+=1;dep=max(dep,d)
        if n>limit:raise RuntimeError(('budget',n,len(todo),a,b))
        try:
            ds=shells(I(a,b)); low=[(x.lo,w) for x,w in ds]
            # For u<=cutoff, use lower tail and same first two moments.
            tail=low[11][0]>=refmin and all(x>=cut for i,(x,w) in enumerate(low) if i!=11)
            if tail and min_poly_diff(low,high,cut,mx):leaves+=1;continue
        except ArithmeticError:pass
        if d>30:raise RuntimeError(('depth',a,b))
        m=(a+b)/2;todo.extend([(m,b,d+1),(a,m,d+1)])
    return n,leaves,dep
if __name__=='__main__':
    print('small-t threshold nodes',small_test(),flush=True)
    print('far-t interval nodes, leaves, depth',far_test(),flush=True)
