"""Exact affine equality face of angular kernel certificate; d=5 or 6, optional d=8.
All coefficient rows over Q using the conjugate components in Q(sqrt(1729)).
"""
from pathlib import Path
import sys
from face42 import K,Q,R,triangles,q
import sympy as s, json
# Import definitions, not angular kernel repeated experiment.
exec(Path(__file__).with_name('jets42.py').read_text().split('rows=[]')[0])
def get_problem(d):
 kernels=[];blocks=[];basis_all=[]
 for k in range(d+1):
  n=d-k+1; basis=[[Q(v) for v in vec] for vec in R[k][:n,:n].nullspace()]; basis_all.append(basis)
  if basis:
   block=[]
   for i,p in enumerate(basis):
    for j in range(i,len(basis)):
     block.append((i,j,len(kernels)));kernels.append((k,p,basis[j],1 if i==j else 2))
   blocks.append((k,len(basis),block))
 # Complete nonnegative weight cone on [-1,q] of degree <=2d-2,
 # with required zeros at -3q,-A,-B,q. Factor degree seven,
 # remaining odd degree 2d-9: interval SOS (Markov-Lukacs).
 sk=[]
 t=s.Symbol('t');base=(s.Rational(3,10)-t)*(t+s.Rational(9,10))**2*(t*t+s.Rational(73,100)*t+s.Rational(9,100))**2
 for k,factor in [(-2,1+t),(-1,s.Rational(3,10)-t)]:
  sp=[[Q(int(i==j)) for i in range(d-4)] for j in range(d-4)]
  ix=[]
  for i in range(len(sp)):
   for j in range(i,len(sp)):
    ix.append((i,j,len(kernels)+len(sk)));sk.append((k,sp[i],sp[j],1 if i==j else 2))
  blocks.append((k,len(sp),ix));basis_all.append(sp)
 def spec(k,p,r,a,b,c):
  def baseJ(t):return (J(s.Rational(3,10))-t)*(t+J(s.Rational(9,10)))**2*(t*t+J(s.Rational(73,100))*t+J(s.Rational(9,100)))**2*(1+t if k==-2 else J(s.Rational(3,10))-t)
  return sum((baseJ(t)*poly(p,t)*poly(r,t)*((1+t)*(J(s.Rational(73,25))-1-t)/3-(u+v)**2) for t,u,v in ((a,b,c),(b,a,c),(c,a,b))),J(0))
 def row(a,b,c):
  tk=[recurrence(a,b,c,d),recurrence(a,c,b,d),recurrence(b,c,a,d)]
  cols=[ker(k,p,r,a,b,c,tk)*n for k,p,r,n in kernels]+[spec(k,p,r,a,b,c)*n for k,p,r,n in sk]+[linear_identity(j,a,b,c) for j in range(2*d+1)]
  en=(a*a+b*b+c*c)/6-J(s.Rational(16787,2500*56))
  return cols,en
 eq=[];ineq=[];desc=[]
 def eq_add(v):
  coeff=[x.to_list() for x in v]
  for l in (1,2):
   eq.append([s.Rational(c[-l].numerator,c[-l].denominator) if len(c)>=l else s.S(0) for c in coeff])
 for tri in triangles:
  a,b,c=[J(v,[K.one if i==j else K.zero for j in range(3)]) for i,v in enumerate(tri)]
  cols,en=row(a,b,c)
  eq_add([x.v for x in cols]+[en.v])
  det=1+2*a*b*c-a*a-b*b-c*c
  print('tri', [float(K.to_sympy(t)) for t in tri], 'det',float(K.to_sympy(det.v)),flush=True)
  if K.to_sympy(det.v).is_positive is True:
   for i,t in enumerate(tri):
    if t!=q: eq_add([x.d[i] for x in cols]+[en.d[i]])
    else: # H'_i <= 0 -> -cols*x <= -en
     ineq.append([-x.d[i] for x in cols]+[-en.d[i]]);desc.append(('cap_deriv',*[str(K.to_sympy(x)) for x in tri],i))
  elif det.v==K.zero:
   # Tangent along face, using any two non-cap coords. Also necessary directional derivative into PSD interior.
   free=[i for i,t in enumerate(tri) if t!=q]
   n=[det.d[i] for i in free]; print('det0 free',free,[str(K.to_sympy(x)) for x in n],flush=True)
   if any(n):
    p=next(i for i in free if det.d[i]!=0)
    for i in free:
     if i!=p: eq_add([x.d[i]*det.d[p]-x.d[p]*det.d[i] for x in cols]+[en.d[i]*det.d[p]-en.d[p]*det.d[i]])
    # H derivative along +det gradient >=0 -> cols <= en
    ineq.append([sum((det.d[i]*x.d[i] for i in free),K.zero) for x in cols]+[sum((det.d[i]*en.d[i] for i in free),K.zero)]);desc.append(('det_inward',*[str(K.to_sympy(x)) for x in tri]))
    # cap inward projected along free coord to remain tangent: direction -e_i+det_i/det_p *e_p
    for i,t in enumerate(tri):
     if t==q:
      ineq.append([-x.d[i]+x.d[p]*det.d[i]/det.d[p] for x in cols]+[-en.d[i]+en.d[p]*det.d[i]/det.d[p]]);desc.append(('det_cap',*[str(K.to_sympy(x)) for x in tri],i))
   else: print('warning no free det grad')
 mat=s.Matrix(eq); rr,piv=mat.rref(); nv=len(kernels)+len(sk)+2*d+1
 if nv in piv: raise RuntimeError('inconsistent extra equalities')
 free=[i for i in range(nv) if i not in piv]; p0=s.zeros(nv,1);N=s.zeros(nv,len(free))
 for j,c in enumerate(free):N[c,j]=1
 for i,c in enumerate(piv):
  p0[c]=rr[i,-1]
  for j,f in enumerate(free):N[c,j]=-rr[i,f]
 assert mat[:,:-1]*p0==mat[:,-1] and mat[:,:-1]*N==s.zeros(mat.rows,len(free))
 print('d, nv, rank, dim',d,nv,len(piv),len(free),flush=True)
 return dict(d=d,kernels=kernels,basis_all=basis_all,blocks=blocks,eq=mat,p0=p0,N=N,ineq=ineq,desc=desc,row=row,free=free)
if __name__=='__main__':
 p=get_problem(int(sys.argv[1]))
 Path(__file__).with_name('affine_interval'+sys.argv[1]+'.json').write_text(json.dumps(dict(free=p['free'],p0=[str(x) for x in p['p0']],N=[[str(x) for x in r] for r in p['N'].tolist()],eq=[[str(x) for x in r] for r in p['eq'].tolist()],ineq=[[str(K.to_sympy(x)) for x in r] for r in p['ineq']],desc=p['desc']),indent=2))
