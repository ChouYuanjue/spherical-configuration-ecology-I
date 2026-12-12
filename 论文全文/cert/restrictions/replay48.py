"""Verify stored force certificates without any floating-point LP or search."""
from fractions import Fraction as F
import json
from pathlib import Path
from verify48 import rational,cols,shells,weak_bound
from interval112 import I,sq,inf,sup
root=Path(__file__).resolve().parent
weak_bound()
data=json.loads((root/'rational_force_certs.json').read_text())
count=0;low=0
for cert in data['certs']:
    h,t,J,m=rational(list(map(F,cert['u'])))
    y=list(map(F,cert['y']))
    assert max(t)==F(cert['cap'])<=F(121,200)
    assert h[0]>h[1] and h[2]>h[3] and h[0]+h[1]>0 and h[2]+h[3]<0
    assert not(h[0]==-h[3] and h[1]==-h[2]) and all(h)
    dots=[sum(a*b for a,b in zip(v,y)) for v in cols(t,J,m)]
    assert min(dots)>=0 and max(dots)>0
    count+=1;low+=max(t)<=F(1,3)
assert (count,low)==(254,12)
print('Exact rational certificates replayed:',count,'(low cap:',low,')')
cert=json.loads((root/'radial_force_cert.json').read_text())
h=list(map(I,map(F,cert['h'])));r=[(1-sq(x)).sqrt() for x in h];t,J,m=shells(h,r,I(0))
order=sorted(range(12),key=lambda j:t[j].midpoint())
assert all(sup(t[i])<inf(t[j]) for i,j in zip(order,order[1:]))
basis=[[I(1)]*12,[x+1 for x in t]]
for k in order[:-1]:
    basis.append([I(0) if j==k or sup(t[j])<inf(t[k]) else t[j]-t[k] for j in range(12)])
y=list(map(F,cert['y']))
dots=[sum((sum((m[e]*J[e][i]*b[e] for e in range(12)),I(0))*y[i] for i in range(4)),I(0)) for b in basis]
assert all(inf(z)>0 for z in dots)
assert [z.bound() for z in dots]==cert['margins']
print('Radial example replay: strictly positive convex-force margin',float(min(inf(x) for x in dots)))
