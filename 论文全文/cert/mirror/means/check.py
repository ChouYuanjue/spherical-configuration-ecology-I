from math import comb,lcm
from fractions import Fraction as F
from math import factorial
def split(a):
 n=len(a)-1
 r=[];s=[]
 for i in range(n+1):
  r.append(a[0]<<(n-i));s.append(a[-1]<<(n-i))
  a=[u+v for u,v in zip(a,a[1:])]
 return r,s[::-1]
def one(a,d=0):
 if min(a)>=0:return 1,d
 if d>22 or a[0]<0 or a[-1]<0:raise ValueError('one')
 (s,t),(u,v)=map(lambda b:one(b,d+1),split(a))
 return s+u,max(t,v)
def two(a,d=0):
 if min(map(min,a))>=0:return 1,d
 if d>42 or min(a[0][0],a[0][-1],a[-1][0],a[-1][-1])<0:raise ValueError('two')
 b,c=zip(*(split(x) for x in a))
 s,t=two(list(zip(*b)),d+1);u,v=two(list(zip(*c)),d+1)
 return s+u,max(t,v)
def convert(a):
 den=lcm(*(x.denominator for x in a))
 return [int(x*den) for x in a]
class P(list):
 def __init__(self,v):
  super().__init__(list(map(F,v if isinstance(v,list) else [v])))
 def __add__(self,o):
  o=P(o)
  return P([(self[i] if i<len(self) else 0)+(o[i] if i<len(o) else 0) for i in range(max(len(self),len(o)))])
 __radd__=__add__
 def __neg__(self):return P([-x for x in self])
 def __sub__(self,o):return self+(-P(o))
 def __rsub__(self,o):return P(o)-self
 def __mul__(self,o):
  o=P(o)
  a=P([0]*(len(self)+len(o)-1))
  for i,x in enumerate(self):
   for j,y in enumerate(o):a[i+j]+=x*y
  return a
 __rmul__=__mul__
 def __pow__(self,n):
  a=P(1)
  for i in range(n):a=a*self
  return a
 def __truediv__(self,x):return self*F(1,x)
 def bern(self,n=None):
  if n==None:n=len(self)-1
  assert len(self)<=n+1
  return [sum(self[j]*F(comb(i,j),comb(n,j)) for j in range(min(i,len(self)-1)+1)) for i in range(n+1)]
def val(c,t):return sum(x*t**i for i,x in enumerate(c))
def ref(n,s):
 return (8*4**n+4*2**n+16*sum(comb(n,2*i)*2**(n-i) for i in range(n//2+1)))/(3*s)**n
def trial(n,c,T,cut=0):
 a,b,d,e,f,g,j,k,l,m=map(lambda x:F(x,10**7),c)
 s=1+T
 r=P([-1,2])
 A=(((1+r)/s)**n-val([a,b,d,e],r)).bern(n)
 w=one(convert(A))
 # Q((r+t)/2,(r-t)/2) expansion
 B=[r**i for i in range(4)]
 L=[p.bern(n) for p in B]
 Q=[[F(0)]*4 for i in range(4)]
 for degree,x in enumerate([f,g,j,k]):
  for i in range(degree+1):Q[i][degree-i]+=x*F(comb(degree,i),2**degree)
 Q[0][2]+=l/4;Q[1][1]-=l/2;Q[2][0]+=l/4
 Q[0][3]+=m/8;Q[1][2]-=m/8;Q[2][1]-=m/8;Q[3][0]+=m/8
 V=[A[u]+A[v]-sum(Q[i][j]*L[i][u]*L[j][v] for i in range(4) for j in range(4-i)) for u in range(n+1) for v in range(n+1)]
 V=convert(V);y=two([V[i:i+n+1] for i in range(0,len(V),n+1)])
 t=P([T,1-T]);h=(1+t)/2;o=1-h
 r1=b/2+3*e/10;r2=d/2;r3=e/2
 assert min(r1,r2,r3)>0
 c1=h*(g+(3*k*h+m*o)/5)**2
 c2=2*(j*j*h*h+l*l*o*o-j*l*h*o)/3
 c3=(6*k*k*h**3+4*m*m*h*o*o-6*k*m*h*h*o)/15
 top=((1+t)/s)**n-val([a,b,d,e],t)
 Y=ref(n,s)
 C=28*a-4*b+F(20,3)*d-4*e
 Q0=8*f+8*(j*h+l*o)/3-2*(val([f,g,j,k],h)+(l+m*h)*o*o)
 R=top+C-Y+Q0-c1/(4*r1)-c2/(4*r2)-c3/(4*r3)-cut
 z=one(convert(R.bern()))
 return w,y,z

T=F(53,100)
CUTS=[1225,1436,-404,-2212,-2630,-1322,1567,5710,10771,16415,22384,28465,34492,40340]
COEFF=[
[1768934,7621336,11125491,5461498,104390,-368466,-2551050,-2400448,-506623,-368902],
[1058869,6758881,12442850,7081914,203703,-535849,-3750913,-3485094,-582065,1170213],
[572854,5906012,12710087,7804641,261377,-610752,-4291523,-3949083,-474123,2701398],
[246855,5108233,12288448,7888430,287018,-642193,-4403808,-3995022,-308884,3971398],
[29917,4386999,11520743,7632811,294381,-628706,-4314428,-3891855,-214045,4545933],
[-100462,3734278,10453133,7060800,277880,-583112,-3993533,-3588735,-79749,4769232],
[-178670,3162250,9347124,6417810,255047,-518314,-3615490,-3258722,-9640,4574676],
[-222605,2672009,8277255,5758714,235737,-473174,-3263103,-2922162,20521,4411060],
[-240772,2251062,7244956,5087655,212413,-420036,-2893028,-2582098,4796,3880370],
[-241651,1888928,6284574,4448867,188925,-372013,-2526727,-2239927,11061,3504387],
[-229515,1574884,5387798,3840133,163506,-315767,-2188633,-1950930,35983,3110660],
[-209977,1305525,4570479,3275448,138970,-267083,-1859073,-1658933,57811,2751023],
[-187909,1078407,3852302,2773917,117421,-224112,-1574011,-1408446,84389,2475027]
]
def main():
 if not __debug__:raise RuntimeError("Use ordinary Python, without -O.")
 h=F(87464,10**5); c=F(-1,10)
 assert h*h<(1+T)/2
 cap=2*(1+h)*(h-c)**2+8*(2*c-1)/3-8*c*c
 assert cap>0
 w=cap**2/(F(4,5)+4*(1-2*c)**2/9+5*(F(3,5)-2*c+c*c)**2/9)/(1+T)**3
 assert w>F(CUTS[0],10**5)
 assert len(COEFF)==13 and len(CUTS)==14
 count=depth=0
 for n,c0 in enumerate(COEFF,4):
  w,y,z=trial(n,c0,T,F(CUTS[n-3],10**5))
  print(n, CUTS[n-3], w,y,z)
  count+=w[0]+y[0]+z[0];depth=max(depth,w[1],y[1],z[1])
 assert ref(17,1+T)<1
 # x^(-3) times the exponential sum, mapped by x=u/(1-u).
 b=[F(CUTS[n-3],10**5*factorial(n)*comb(13,n-3)) for n in range(3,17)]
 g=one(convert(b))
 assert b[0]>0 and b[-1]>0
 print('continuous exponent check',g)
 print('PASS',count+g[0],'leaves, depth',max(depth,g[1]))
if __name__=='__main__':main()
