'''Mirror symmetry with 2 fixed points in center-zero tight frame, cap 1/3.'''
from interval112 import I,F,S,sq
from verify_cs7 import Jet

def projections(c,t):
    C=(1-t*t)/(1+t*t);T=2*t/(1+t*t);R=I(3).sqrt()
    cs=[C,(-C-T*R)/2,(-C+T*R)/2]
    ss=[T,(-T+C*R)/2,(-T-C*R)/2]
    a=((1-c*c)*8/9).sqrt();b=((2+6*c*c)/9).sqrt()
    return [(x*a-c/3,y*b) for x,y in zip(cs,ss)]

def jets(c,t,which):
    if which=='c':c=Jet(c,1);t=Jet(t)
    else:c=Jet(c);t=Jet(t,1)
    p=projections(c,t);u=[x*x+y*y for x,y in p];z=[(1-v).sqrt() for v in u]
    a=u[1]-F(2,3);b=p[1][0]*p[2][0]+p[1][1]*p[2][1]+z[1]*z[2]-F(1,3)
    return a,b

# local derivative inequalities. At c*=1/sqrt(3), t=0, A=B=0.
cl=F(57,100);ch=F(585,1000);th=F(1,100)
def local():
    a,b=jets(I(cl,ch),I(0,th),'c');e,f=jets(I(cl,ch),I(0,th),'t')
    # A_c>0; A_t>0; B_c<0, and min A_t * min(-B_c) > max A_c * max|B_t|.
    assert a.d.lo>0 and e.d.lo>0 and b.d.hi<0
    bt=max(abs(f.d.lo),abs(f.d.hi));assert e.d.lo*(-b.d.hi)>a.d.hi*bt
    print('local derivative intervals', [tuple(float(F(v,S)) for v in (d.lo,d.hi)) for d in (a.d,e.d,b.d,f.d)],flush=True)

def outside(c,t):
    p=projections(c,t);u=[sq(x)+sq(y) for x,y in p]
    if any(x.lo>I(F(2,3)).hi for x in u):return True
    # Since every pair has cap <=1/3, condition its norm squared <=2/3 before taking sqrt.
    z=[I(max(0,S-x.hi),min(S,S-x.lo),True).sqrt() for x in u]
    s=(1-sq(c)).sqrt();q=I(F(1,3)).hi
    for x,y in p:
        if (c*x+s*y).lo>q or (c*x-s*y).lo>q:return True
    for i in range(3):
        for j in range(i):
            if (p[i][0]*p[j][0]+p[i][1]*p[j][1]+z[i]*z[j]).lo>q:return True
    return False

def certify(limit=20000):
    todo=[(F(0),F(817,1000),F(0),F(578,1000),0)];n=0;dmax=0;localn=0;out=0
    while todo:
        a,b,c,d,k=todo.pop();n+=1;dmax=max(k,dmax)
        if n>limit:raise RuntimeError(('budget',n,len(todo)))
        if cl<=a<=b<=ch and d<=th:localn+=1;continue
        try:
            if outside(I(a,b),I(c,d)):out+=1;continue
        except ArithmeticError:pass
        if k>=40:raise RuntimeError(('depth',a,b,c,d))
        if b-a>=d-c:
            m=(a+b)/2;todo.extend([(a,m,c,d,k+1),(m,b,c,d,k+1)])
        else:
            m=(c+d)/2;todo.extend([(a,b,c,m,k+1),(a,b,m,d,k+1)])
    print('global nodes, excluded leaves, local leaves, depth',n,out,localn,dmax)

if __name__=='__main__':local();certify()
