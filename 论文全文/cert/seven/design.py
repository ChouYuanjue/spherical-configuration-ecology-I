'''Exact interval local certificate for the centered tight 7-point cap problem.
Jacobian, point group and chord separation.'''
from interval112 import I, inf,sup,exp
from fractions import Fraction as F
import itertools as it,json
from pathlib import Path
P=Path(__file__).parent

def dot(x,y):return sum((a*b for a,b in zip(x,y)),I(0))
def det(M):
 A=[r[:] for r in M];s=I(1);piv=[];n=len(A)
 for i in range(n):
  j=max(range(i,n),key=lambda j:max(A[j][i].lo,-A[j][i].hi))
  if i!=j:A[i],A[j]=A[j],A[i];s=-s
  p=A[i][i];assert p.lo>0 or p.hi<0; s=s*p;piv.append(p.bound())
  for j in range(i+1,n):
   k=A[j][i]/p
   for l in range(i+1,n):A[j][l]=A[j][l]-k*A[i][l]
 return s,piv

def main():
 a=(-1-I(14).sqrt())/6;b=-(1+2*a)/4;r=(1-a*a).sqrt();u=((I(F(7,3))-2*r*r)/4).sqrt();v=I(F(7,12)).sqrt();q=a*b+r*u
 X=[[I(0),I(0),I(1)],[r,I(0),a],[-r,I(0),a]]+[[s*u,t*v,b] for s,t in it.product([-1,1],repeat=2)]
 G=[[dot(x,y) for y in X] for x in X]; E=list(it.combinations(range(7),2)); active=[(1,5),(1,6),(2,3),(2,4)]
 for i,j in E:
  if (i,j) in active:assert (G[i][j]-q).lo<=0<=(G[i][j]-q).hi
  else:assert G[i][j].hi<q.lo
 # equations unit, center, traceless frame, rotation slice, active edge differences
 R=[]
 for i,x in enumerate(X):R.append([2*X[j][k] if j==i else I(0) for j in range(7) for k in range(3)])
 for k in range(3):R.append([I(int(j==k)) for i in range(7) for j in range(3)])
 for a0,b0 in [(0,0),(1,1),(0,1),(0,2),(1,2)]:R.append([int(k==a0)*x[b0]+int(k==b0)*x[a0] for x in X for k in range(3)])
 for k in range(3):
  l,m=(k+1)%3,(k+2)%3;R.append([int(j==m)*x[l]-int(j==l)*x[m] for x in X for j in range(3)])
 def edge(e):i,j=e;return [X[j][k] if l==i else X[i][k] if l==j else I(0) for l in range(7) for k in range(3)]
 D=[edge(e) for e in active]; R += [[x-y for x,y in zip(d,D[-1])] for d in D[:-1]]
 z,p=det(R);print('q',q.midpoint(),'det',z.midpoint(),z.bound());assert -16647<inf(z)<sup(z)<-16646
 # verify the PBP critical crossing sign with the same kernel
 c=(I(5).sqrt()-1)/4;d=-(I(5).sqrt()+1)/4;cross=I(1)-I(5).sqrt()/2*(exp(c)-exp(d));assert cross.hi<0;print('D(exp)',cross.midpoint(),cross.bound())
 levels=[a,b,2*a*a-1,1-2*u*u,1-2*v*v,2*b*b-1,a*b+r*u,a*b-r*u]
 assert all(x.hi<y.lo or y.hi<x.lo for x,y in it.combinations(levels,2))
 print('Levels:',[x.midpoint() for x in levels])
 # Exact group: distinct row profiles pin the pole and base pair; remaining rectangle symmetry at most 4.
 # Disjointness of edge intervals is used directly for all permutations.
 def overlap(x,y):return max(x.lo,y.lo)<=min(x.hi,y.hi)
 perms=[p for p in it.permutations(range(7)) if all(overlap(G[i][j],G[p[i]][p[j]]) for i,j in E)]
 assert len(perms)==4;print('point group upper bound',len(perms))
 out=dict(q=q.bound(),a=a.bound(),b=b.bound(),X=[[v.bound() for v in x] for x in X],determinant=z.bound(),pivots=p,cross=cross.bound(),active=active,possible_automorphisms=[list(x) for x in perms])
 (P/'design.json').write_text(json.dumps(out,indent=2))
if __name__=='__main__':main()
