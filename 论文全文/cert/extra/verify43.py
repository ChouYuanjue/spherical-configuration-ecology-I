"""Reconstruct every used inequality and check saved Farkas certificates.
No NumPy, SciPy, LP or numerical eigenvalue test needed for this verifier.
All arithmetic in Q(sqrt(1729))."""
from pathlib import Path
from sympy.polys.matrices import DomainMatrix
import sympy as s, json,sys
from prepare43 import get_problem as original,K,Q,J
from prepare_spectral43 import get_problem as squares,J as Js
from prepare_interval43 import get_problem as interval,J as Ji
from functools import lru_cache
@lru_cache(None)
def get(mode,d):return {'original':original,'spectral':squares,'interval':interval}[mode](d)
def sign(x):
 c=x.to_list(); a=c[-1] if c else 0; b=c[-2] if len(c)==2 else 0
 if b==0:return int(a>0)-int(a<0)
 if a==0:return int(b>0)-int(b<0)
 if a>0 and b>0:return 1
 if a<0 and b<0:return -1
 return (int(a*a>1729*b*b)-int(a*a<1729*b*b))*(1 if a>0 else -1)
results=[]
for file in ([Path(__file__).with_name(n) for n in sys.argv[1:]] if len(sys.argv)>1 else sorted(Path(__file__).parent.glob('farkas*.json'))):
 data=json.loads(file.read_text());d=data['d'];step=data['step'];mode='interval' if 'interval' in file.name else 'spectral' if 'spectral' in file.name else 'original';P=get(mode,d)
 N=P['N'];p0=P['p0'];nv=N.rows
 assert N==s.Matrix([[s.sympify(x) for x in row] for row in data['N']]);assert p0==s.Matrix([s.sympify(x) for x in data['p0']])
 # Check the full affine equalities (including tangent conditions at rank-two faces).
 assert P['eq'][:,:-1]*N==s.zeros(P['eq'].rows,N.cols) and P['eq'][:,:-1]*p0==P['eq'][:,-1]
 rs=[]
 for desc in data['support']:
  if desc[0]=='tri':
   _,a,b,c=desc
   assert -step<=a<=b<=c<=3*step//10
   assert step**3+2*a*b*c-step*(a*a+b*b+c*c)>=0
   cols,en=P["row"](*({"original":J,"spectral":Js,"interval":Ji}[mode](s.Rational(t,step)) for t in (a,b,c)));r=[x.v for x in cols]+[en.v]
  elif desc[0]=='deriv':r=P['ineq'][desc[1]]
  elif desc[0]=='psd':
   _,k,*v=desc; nb,idx=next((n,i) for b,n,i in P['blocks'] if b==k);assert len(v)==nb and any(v)
   r=[K.zero]*(nv+1)
   for i,j,col in idx:r[col]=Q(-v[i]*v[j]*(1 if i==j else 2))
  else:raise ValueError(desc)
  rs.append(r)
 assert rs==[[Q(s.sympify(x)) for x in row] for row in data['rows']]
 mat=DomainMatrix(rs,(len(rs),nv+1),K);aa=mat[:,:-1]*DomainMatrix.from_Matrix(N).convert_to(K)
 b=(mat[:,-1:]-mat[:,:-1]*DomainMatrix.from_Matrix(p0).convert_to(K)).to_list();b=[x[0] for x in b]
 y=[Q(s.sympify(x)) for x in data['weights']]
 assert all(sign(v)>=0 for v in y) and sum(y,K.zero)==K.one
 assert all(sum((u*v for u,v in zip(y,col)),K.zero)==K.zero for col in zip(*aa.to_list()))
 val=sum((u*v for u,v in zip(y,b)),K.zero);assert val==Q(s.sympify(data['value'])) and sign(val)<0
 # explicit rational interval -0.1 < val < -1/10000 for all current certificates
 assert sign(val+Q(s.Rational(1,10)))>0 and sign(val+Q(s.Rational(1,10000)))<0
 res=dict(file=file.name,mode=mode,d=d,rank=len(P['free']),constraints=len(rs),positive=sum(sign(x)>0 for x in y),negative_value_display=float(K.to_sympy(val)),verified=True)
 print('PASS',res,flush=True);results.append(res)
Path(__file__).with_suffix('.json').write_text(json.dumps(results,indent=2))
