from riesz.proof import P as Poly,u,v,t,F,math,itertools as it,Path,json
import time
P=Path(__file__).resolve().parent
def getpoly(data):
 assert F(data['lo'])==F(-391,500) and F(data['hi'])==F(222001,1000000)
 out=Poly()
 values=[F(-391,500)+F(1004001,1000000)*a for a in [u,v,t]]
 for term in data['terms']:
  w=F(term['w']);l=term['l'];assert w>=0 and l>=0
  h=list(map(F,term['v']))
  c=h.pop(0) if l==0 else 0
  p=[]
  for a in [u,v,t]:
   x=2*a-1
   L=[Poly(1),x]
   for j in range(2,len(h)): L.append(((2*j-1)*x*L[-1]-(j-1)*L[-2])/j)
   p.append(sum(i*j for i,j in zip(h,L)))
  A=Poly(F(c*c,10))
  for a,y in zip(values,p):
   D=Poly(1)
   for _ in range(l): D*=1-a*a
   A+=(D*y*y+2*c*y)/5
  for i,j,k in [(0,1,2),(0,2,1),(1,2,0)]:
   a,b,z=values[i],values[j],values[k]
   R,S=Poly(1),z-a*b
   for _ in range(l):R,S=S,2*(z-a*b)*S-(1-a*a)*(1-b*b)*R
   A+=R*p[i]*p[j]
  out+=w*A
 return {k:v for k,v in out.items() if v}
def main():
 data=json.load(open(P/'coeff.json'));start=time.monotonic();poly=getpoly(data);d=max(max(e) for e in poly);n=d+1
 print('degrees',d,'terms',len(poly.items()),'secs',time.monotonic()-start,flush=True)
 # root Bernstein transform exact: b_i = sum_{k<=i} power_k C(i,k)/C(d,k).
 a=[F(0)]*(n**3)
 ix=lambda i,j,k:(i*n+j)*n+k
 for (i,j,k),v in poly.items():a[ix(i,j,k)]=F(v)
 B=[[F(math.comb(i,k),math.comb(d,k)) if k<=i else F(0) for k in range(n)] for i in range(n)]
 for axis in range(3):
  b=[F(0)]*len(a)
  for p,q in it.product(range(n),repeat=2):
   def index(i):return ix(i,p,q) if axis==0 else (ix(p,i,q) if axis==1 else ix(p,q,i))
   line=[a[index(i)] for i in range(n)]
   for i in range(n):b[index(i)]=sum(B[i][k]*line[k] for k in range(i+1))
  a=b;print('transform axis',axis,'sec',time.monotonic()-start,flush=True)
 S=2**40;up=[-((-v.numerator*S)//v.denominator) for v in a];assert max(map(abs,up))<2**61
 root=str(d)+'\n'+' '.join(map(str,up))+'\n'
 if (P/'bern.txt').exists():
  assert (P/'bern.txt').read_text()==root
  print('Exact root coefficient replay passed')
 else:(P/'bern.txt').write_text(root)
 print('Bernstein root range',float(min(a)),float(max(a)),'sec',time.monotonic()-start,flush=True)

main()
