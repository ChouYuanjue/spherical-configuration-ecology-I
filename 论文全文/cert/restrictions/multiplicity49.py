"""General eight-point high-inner-product multiplicity exclusion.
Uses the two-node cubic Hermite lower bound and finite power comparisons.
Only integer outward interval operations; no configuration search.
"""
from samesign49 import I,S,Q
from fractions import Fraction as F

def div(x,y):
    assert y.lo>0
    r=I(S*S//y.hi,-((-S*S)//y.lo),True)
    return x*r

def data():
    D=I(33).sqrt();r=(-3-D)*F(1,12);s=(-3+D)*F(1,12)
    wr=div(28*s+4,s-r);ws=28-wr
    assert r.lo>-S and s.hi<S and r.hi<0<s.lo and (r+2*s).hi<0
    assert wr.lo>0 and ws.lo>0
    return r,s,wr,ws

def cert(m,c):
    r,s,wr,ws=data();q=I(c);d=s-r;u=div(q-r,d)
    assert u.lo>S
    u2=u.pow(2);u3=u.pow(3);rt=I(2).sqrt()
    # f at r and s, Hermite value at c, quadrature lower bound.
    # The tail is checked after normalization by (4/3)^k.
    z=(1+q)*F(3,4);zp=(2+rt)*F(1,4);zm=(2-rt)*F(1,4)
    tail=None;min_margin=None
    for k in range(4,301):
        normref=8+4*I(F(1,2)).pow(k)+8*zp.pow(k)+8*zm.pow(k)
        if (m*z.pow(k)).lo>normref.hi:tail=k;break
        fr=(1+r).pow(k);fs=(1+s).pow(k)
        gr=k*(1+r).pow(k-1);gs=k*(1+s).pow(k-1)
        h=(2*u3-3*u2+1)*fr+(u3-2*u2+u)*d*gr+(-2*u3+3*u2)*fs+(u3-u2)*d*gs
        L=wr*fr+ws*fs
        Eref=8*I(F(4,3)).pow(k)+4*I(F(2,3)).pow(k)+8*((2+rt)*F(1,3)).pow(k)+8*((2-rt)*F(1,3)).pow(k)
        gap=L+m*((1+q).pow(k)-h)-Eref
        if gap.lo<=0:return None,k,float(F(gap.lo,S))
        min_margin=gap.lo if min_margin is None else min(min_margin,gap.lo)
    if tail is None:return None,301,0
    return (tail,float(F(min_margin,S)) if min_margin is not None else None),None,None

if __name__=='__main__':
    for m,p,K in [(2,572,10),(3,523,10),(4,489,9),(6,450,7),(8,425,6),(12,382,4)]:
        c=F(p,1000);out,k,g=cert(m,c)
        assert k is None and out[0]==K
        print(m,str(c),out)
