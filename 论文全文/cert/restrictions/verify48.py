"""Exact four-height force-cone certificate tests and explicit weak-soft bound.
No continuous-domain conclusion is drawn from the finite tests.
The replay uses exact rational and interval arithmetic.
"""
from fractions import Fraction as F
from itertools import combinations,combinations_with_replacement,product
from math import sqrt
import json
from interval112 import I,sq,inf,sup,exp

def shells(h,r,zero=F(0)):
    t=[]; grad=[]; mult=[]
    def push(s,j,m):t.append(s);grad.append(j);mult.append(m)
    for i in range(4):
        j=[zero for _ in range(4)];j[i]=4*h[i];push(2*h[i]*h[i]-1,j,1)
    for i,k in [(0,1),(2,3)]:
        for sign in [1,-1]:
            j=[zero for _ in range(4)]
            j[i]=h[k]-sign*h[i]*r[k]/r[i];j[k]=h[i]-sign*h[k]*r[i]/r[k]
            push(h[i]*h[k]+sign*r[i]*r[k],j,2)
    for i,k in [(0,2),(0,3),(1,2),(1,3)]:
        j=[zero for _ in range(4)];j[i]=h[k];j[k]=h[i];push(h[i]*h[k],j,4)
    return t,grad,mult

def rational(u):
    h=[2*x/(1+x*x) for x in u];r=[(1-x*x)/(1+x*x) for x in u]
    t,J,m=shells(h,r)
    return h,t,J,m

def cols(t,J,m):
    # exact convex interpolation knots (duplicates omitted)
    basis=[[F(1)]*len(t),[x+1 for x in t]]
    basis += [[max(F(0),x-z) for x in t] for z in sorted(set(t)) if -1<z<max(t)]
    return [[sum(m[e]*J[e][i]*v[e] for e in range(len(t))) for i in range(4)] for v in basis]

def weak_bound():
    q=I(F(3,10));s=1-3*sq(q);delta=(sq(s)-4*sq(q)).sqrt();a=((s+delta)/2).sqrt();b=((s-delta)/2).sqrt()
    rmin=((1-q)/2).sqrt();amax=((1+q)/2).sqrt();
    # b0=sin(theta-arcsin amax) = sqrt(1-q^2)*rmin - q*amax
    b0=(1-sq(q)).sqrt()*rmin-q*amax
    # sin(2 alpha* - theta) = 2 a sqrt(1-a^2) q - (1-2 a^2) sqrt(1-q^2)
    L=2*q*(2*a*(1-sq(a)).sqrt()*q-(1-2*sq(a))*(1-sq(q)).sqrt())
    C1=(1+1/rmin)/L;C2=1/(2*b0);C=I(max(inf(C1),inf(C2)),max(sup(C1),sup(C2)))
    K=(12*s-8)/C;eta=K*rmin/14
    assert inf(K)>F(73,1000)
    assert inf(eta)>F(31,10000)
    lam=I(F(3,1000));assert sup(lam*exp(lam))<inf(eta)
    print('q=.3 explicit K lower',float(inf(K)),'soft tail ratio lower',float(inf(eta)),'all soft lambda<=.003 certified')

