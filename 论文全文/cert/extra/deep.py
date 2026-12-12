from pathlib import Path
import numpy as np
from make_three_cert33 import main
main()
d,*coef=map(int,Path(__file__).with_name('three_bern33.txt').read_text().split())
assert d==20 and len(coef)==21**3 and max(map(abs,coef))<2**61
v=np.array(coef,dtype=np.int64).reshape(21,21,21)
S=2**40
B=10**6*S
def split(z,k):
 z=np.ascontiguousarray(np.moveaxis(z,k,0)).copy()
 a,b=np.empty_like(z),np.empty_like(z)
 a[0],b[d]=z[0],z[d]
 for j in range(1,d+1):
  n=d-j+1
  z[:n]=(z[:n]+z[1:n+1]+1)>>1
  a[j],b[d-j]=z[0],z[n-1]
 return (np.moveaxis(a,0,k),np.moveaxis(b,0,k))
count=0
stack=[(((0,S),)*3,v,0)]
maxdepth=0
upper=-2**63
while stack:
 box,z,l=stack.pop()
 count+=1
 maxdepth=max(maxdepth,l)
 if any(box[i][0]>box[i+1][1] for i in (0,1)):continue
 T=[tuple(-782000*S+1004001*x for x in a) for a in box]
 hi=max(a*b*c for a in T[0] for b in T[1] for c in T[2])
 if B**3+2*hi-B*sum(max(0,a,-b)**2 for a,b in T)<0:continue
 r=int(z.max())
 if r<0:
  upper=max(upper,r)
  continue
 k=l%3
 a,b=box[k]
 assert (a+b)%2==0 and a<b
 m=(a+b)//2
 for iv,u in zip(((a,m),(m,b)),split(z,k)):
  stack.append((box[:k]+(iv,)+box[k+1:],u,l+1))
print('PASS',count,maxdepth,upper,'/',S)
