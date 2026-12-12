"""Exact checks of the two and three largest inner product averages."""
from check import *
from math import isqrt
DATA=[
 (2,485,[
 1690,5416,10227,15396,20571,25700,30297,34229,37659,40446,42706,44503,45800],
 [1636,5177,10018,15355,21144,26966,32618,38173,43173,48056,52560,56351,59392],
 [400,120,-900,-960,650,4000,9000,14800,21000,27400,33600,39500,45000,49900]),
 (3,465,[
 1383,4445,8355,12524,16649,20702,24266,27237,29765,31735,33253,34382,35090],
 [1441,4553,8708,13367,18192,23061,27733,31988,35923,39463,42614,45382,48154],
 [180,-20,230,2050,5700,11100,18100,25500,32900,40100,46800,52800,58200,62800])]
def marked(n,c,T,cut,rk,alpha,beta):
 a,b,d,e,f,g,j,k,l,m=map(lambda x:F(x,10**7),c)
 s=F(153,100)
 r=P([-1,2])
 A=(((1+r)/s)**n-val([a,b,d,e],r)).bern(n)
 line=(alpha+beta*(r-T)).bern(n)
 w=one(convert([a-b for a,b in zip(A,line)]))
 # Q((r+t)/2,(r-t)/2) expansion
 B=[r**i for i in range(4)]
 L=[p.bern(n) for p in B]
 Q=[[F(0)]*4 for i in range(4)]
 for degree,x in enumerate([f,g,j,k]):
  for i in range(degree+1):Q[i][degree-i]+=x*F(comb(degree,i),2**degree)
 Q[0][2]+=l/4;Q[1][1]-=l/2;Q[2][0]+=l/4
 Q[0][3]+=m/8;Q[1][2]-=m/8;Q[2][1]-=m/8;Q[3][0]+=m/8
 V=[A[u]+A[v]-sum(Q[i][j]*L[i][u]*L[j][v] for i in range(4) for j in range(4-i)) for u in range(n+1) for v in range(n+1)]
 res=[]
 for mult in range(1, min(rk,3)):
  D=convert([x-line[i//(n+1)]-(mult-1)*line[i%(n+1)] for i,x in enumerate(V)])
  res.append(two([D[i:i+n+1] for i in range(0,len(D),n+1)]))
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
 R=R+(rk-1)*alpha-beta*(t-T)
 z=one(convert(R.bern()))
 return [w]+res+[z]


def main():
 if not __debug__:raise RuntimeError("Use ordinary Python, without -O.")
 for rk,ti,A,B,C in DATA:
  assert len(A)==len(B)==13 and len(C)==14
  t=F(ti,1000)
  h=F(isqrt((1+t).numerator*10**12//(2*(1+t).denominator)),10**6)
  c=F(-1,10)
  assert h*h<=(1+t)/2
  cap=2*(1+h)*(h-c)**2+8*(2*c-1)/3-8*c*c
  assert cap>0
  w=cap**2/(F(4,5)+4*(1-2*c)**2/9+5*(F(3,5)-2*c+c*c)**2/9)/F(153,100)**3
  assert w>F(C[0],10**5)
  out=[]
  for n,co in enumerate(COEFF,4):
   alpha=F(A[n-4]-8,10**5)
   beta=F(B[n-4],10**4)
   assert beta>0
   res=marked(n,co,t,F(C[n-3],10**5),rk,alpha,beta)
   print(rk,n,*res)
   out+=res
  assert ref(17,1+t)<rk
  b=[F(C[n-3],10**5*factorial(n)*comb(13,n-3)) for n in range(3,17)]
  out.append(one(convert(b)))
  print('PASS',rk,sum(x for x,d in out),'leaves, depth',max(d for x,d in out))
if __name__=='__main__':main()
