"""Exact audit of symbolic identities and a counterexample to naive radial symmetrization.
Only stdlib for the interval part; SymPy for polynomial identities.
Not a search for global minima."""
from fractions import Fraction as F
from interval112 import I,exp,inf,sup,sq,S

def interval_check():
    # a,-b in xz, c,-d in yz. At r=1, vary (a,b,c,d)=(A+rx,B+ry,B-ry,A-rx).
    heights=[F(9509,12000),F(1283,4000),F(783,2000),F(2981,4000)]
    a,b,c,d=map(I,heights)
    A=(a+d)/2;B=(b+c)/2;x=(a-d)/2;y=(b-c)/2
    vv=[a,b,c,d];der=[x,y,-y,-x];rr=[(1-sq(v)).sqrt() for v in vv]
    shells=[]
    for i in range(4):shells.append((2*sq(vv[i])-1,4*vv[i]*der[i],1))
    for i,j in [(0,1),(2,3)]:
        for sign in [1,-1]:
            t=-vv[i]*vv[j]+sign*rr[i]*rr[j]
            dt=-(der[i]*vv[j]+vv[i]*der[j])-sign*(vv[i]*der[i]*rr[j]/rr[i]+vv[j]*der[j]*rr[i]/rr[j])
            shells.append((t,dt,2))
    for i,j,sgn in [(0,2,1),(1,3,1),(0,3,-1),(1,2,-1)]:
        shells.append((sgn*vv[i]*vv[j],sgn*(der[i]*vv[j]+vv[i]*der[j]),4))
    hi=max(sup(t) for t,_,_ in shells)
    assert hi<F(1,3)
    # f(t)=exp(300*(t-1/3))/300, positive legitimate exponent weight.
    ans=sum((m*dt*exp(300*(t-I(F(1,3)))) for t,dt,m in shells),I(0))
    assert sup(ans)<-F(1,100000)
    assert inf(ans)>-F(1,100)
    print('exact radial example heights',heights)
    print('max_t upper',float(hi),'energy radial derivative outward interval',float(inf(ans)),float(sup(ans)))
    # Geometry-only centroid lower bound for equal-radius Cs2.
    L=(2*I(2).sqrt()+I(5).sqrt()-5)/I(3).sqrt()
    assert inf(L)>F(37,1000)
    print('Cs2 equal radius centroid bound',float(inf(L)),float(sup(L)))
    # Strict bounds used in four-height proof.
    C=4*3*sq(I(3).sqrt()-1)
    K=(I(3).sqrt()+I(F(3,2)).sqrt())**2/3+3*I(2).sqrt()+3/(2*I(2).sqrt())
    assert sup(C)<7 and sup(K)<9
    print('l-tail constant upper',float(sup(C)),'k-prime upper',float(sup(K)))

def symbolic():
    import sympy as s
    A,B,x,z=s.symbols('A B x z');a,b,c,d=A+x,B+x,B-x,A-x
    FF=[4-2*(a*a+b*b),4-2*(c*c+d*d),2*(a*a+b*b+c*c+d*d)]
    M2=(sum(v*v for v in FF)-8)/2
    expected=16*(3*(A*A+B*B)-2+(A+B)**2)*x*x+48*x**4
    assert s.expand(M2-M2.subs(x,0)-expected)==0
    delta=A-B;p=A*B
    ph=p+delta*x-x*x;pl=p-delta*x-x*x;v=s.symbols('v')
    expr=(delta-2*x)*v*v-(delta+2*x)*(v-2*delta*x)**2
    assert s.expand(expr-4*x*(-v*v+delta*(delta+2*x)*v-delta**2*x*(delta+2*x)))==0
    loss=8*x*(2*a*a-1+a*d)-4*d*(2*a*a-2*d*d)
    assert s.expand(loss-8*x*(2*(a*a-d*d)-a*d-1))==0
    p1,p2,T=s.symbols('p1 p2 T')
    wprod1=1-T+2*p1+p1*p1;wprod2=1-T+2*p2+p2*p2;wsum2=2-T+2*p2
    calc=wprod1-wprod2+s.Rational(4,3)*wsum2-s.Rational(16,9)
    assert s.expand(calc.subs(T,s.Rational(2,3)+p1+p2)-(p1-p2)*(s.Rational(2,3)+p1+p2))==0
    print('all four symbolic identities passed')
if __name__=='__main__':
    interval_check();symbolic()
