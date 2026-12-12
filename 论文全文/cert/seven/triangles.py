'''Complete threefold-rotation competitor exclusion for the C1 inverse-design test.
Convex divided differences minimize the relative phase at pi/3 for all fixed heights.
2D interval bisection + mean-value bound; exact rational coverage.'''
from interval112 import *
from pathlib import Path
import json,time
P=Path(__file__).resolve().parent;q=F(222001,1000000);target=F('39.59590');r=F(694,1000)
# |a|,|b| <= sqrt((1+2q)/3) < .694; pole yields a,b<=q; reorder a<=b.
assert r*r>(1+2*q)/3

def fun(a,b):
 R=(1-sq(a)).sqrt()*(1-sq(b)).sqrt();c=a*b+R/2;d=a*b-R
 va=[a,b,(3*sq(a)-1)/2,(3*sq(b)-1)/2,c,c,d];E=6*sum(exp(x/2) for x in va);return E,c,R,d,va

def test(box):
 a,b=[I(*z) for z in box]
 if inf(a)>sup(b) or inf(sq(a))>(1+2*q)/3 or inf(sq(b))>(1+2*q)/3:return 'geometry',None
 E,c,R,d,va=fun(a,b)
 if inf(c)>q:return 'cap',None
 # interval mean-value using analytic derivative, plus direct bound
 da=-(a/(1-sq(a)))*R;db=-(b/(1-sq(b)))*R;ea=[3*exp(x/2) for x in va];g=[ea[0]+3*a*ea[2]+2*ea[4]*(b+da/2)+ea[6]*(b-da),ea[1]+3*b*ea[3]+2*ea[4]*(a+db/2)+ea[6]*(a-db)]
 mid=[(l+u)/2 for l,u in box];E0=fun(*map(I,mid))[0];lb=max(inf(E),inf(E0+sum(v*I(l-m,u-m) for v,(l,u),m in zip(g,box,mid))))
 if lb>target:return 'energy',lb-target
 return None,None
if __name__=='__main__':
 stack=[([(-r,q),(-r,q)],'')];stats={};leaves=[];vis=0;t0=time.monotonic();margin=None
 while stack and vis<100000:
  box,path=stack.pop();vis+=1;kind,gap=test(box)
  if kind:
   stats[kind]=stats.get(kind,0)+1;leaves.append([path,kind]);margin=gap if margin is None else min(margin,gap) if gap is not None else margin;continue
  k=max(range(2),key=lambda j:box[j][1]-box[j][0]);l,u=box[k];m=(l+u)/2
  for bit,half in [('0',(l,m)),('1',(m,u))]:b=box[:];b[k]=half;stack.append((b,path+bit))
 out=dict(visited=vis,stats=stats,margin=str(margin),remaining=len(stack),leaves=leaves);(P/'triangles.json').write_text(json.dumps(out));print('ROTATION3',vis,stats,len(stack),'margin',float(margin),'seconds',time.monotonic()-t0)
 assert not stack
