import sympy as s,itertools
X=s.Matrix(list(itertools.product([-1,1],repeat=3)))
# normalized cube using unnormalized positions for derivative; unknown U scaled by sqrt3; rotations kill using skew moments
u=s.symbols('u0:24');U=s.Matrix(8,3,u)
F=X.T*U+U.T*X
edge=[(i,j) for i,j in itertools.combinations(range(8),2) if (X[i,:]*X[j,:].T)[0]==1]
constraints=[(X[i,:]*U[i,:].T)[0] for i in range(8)]+list(s.ones(1,8)*U)+[ (X.T*U-U.T*X)[i,j] for i,j in itertools.combinations(range(3),2)]
A=s.linear_eq_to_matrix(constraints,u)[0];N=s.Matrix.hstack(*A.nullspace())
J=s.linear_eq_to_matrix([(U[i,:]*X[j,:].T+X[i,:]*U[j,:].T)[0] for i,j in edge],u)[0]*N
K=s.linear_eq_to_matrix(list(F),u)[0]*N
print('slice',N.shape,'edge rank',J.rank(),'F rank',K.rank(),'joint',J.col_join(K).rank())
print('edge null dim',len(J.nullspace()))
for v in J.nullspace():
 V=s.Matrix(8,3,N*v)
 coeff={}
 for a in itertools.product([0,1],repeat=3):
  w=s.Matrix([[s.prod(X[i,j]**a[j] for j in range(3)) for i in range(8)]])
  c=w*V/8
  if c!=s.zeros(1,3):coeff[a]=list(c)
 print(coeff,'F=',X.T*V+V.T*X)
# classify active edges by coordinate flipped. differences within orbit
orbits=[[k for k,(i,j) in enumerate(edge) if X[i,d]!=X[j,d]] for d in range(3)]
L=[]
for o in orbits:L.append(s.Matrix.vstack(*[J[k,:]-J[o[0],:] for k in o[1:]]))
print('orbit ranks',[l.rank() for l in L],'all differences',L[0].col_join(L[1]).col_join(L[2]).rank())
for k in range(3):
 other=[i for i in range(3) if i!=k];B=L[other[0]].col_join(L[other[1]])
 print('two differences ranks',k,B.rank(),'all and F',B.col_join(K).rank())
 for v in B.col_join(K).nullspace():
  out=L[k]*v
  if out!=s.zeros(3,1):
   V=s.Matrix(8,3,N*v); coeff={}
   for a in itertools.product([0,1],repeat=3):
    w=s.Matrix([[s.prod(X[i,j]**a[j] for j in range(3)) for i in range(8)]])
    c=w*V/8
    if c!=s.zeros(1,3):coeff[a]=list(c)
   print(' remaining orbit modes',out,coeff)
# Off-diagonal frame rows and two orbit differences; invariant tangent has 4 dimensions.
Koff=s.linear_eq_to_matrix([F[i,j] for i,j in itertools.combinations(range(3),2)],u)[0]*N
assert N.cols==10 and J.rank()==8 and K.rank()==5
assert s.Matrix.vstack(*L).rank()==6
for k in range(3):
    other=[i for i in range(3) if i!=k]
    rank=s.Matrix.vstack(L[other[0]],L[other[1]],Koff).rank()
    print('two orbit differences + offdiagonal frame, missing orbit',k,':',rank)
    assert rank==6
