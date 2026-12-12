"""Ranks modulo 7. Vertices scaled by sqrt(3), sqrt(2) maps to 3."""
from itertools import combinations_with_replacement
from math import prod
p=7
X=[(3,0,1),(0,3,1),(-3,0,1),(0,-3,1),
   (1,1,-1),(-1,1,-1),(-1,-1,-1),(1,-1,-1)]
assert all(sum(t*t for t in row)%p==3 for row in X)
def pivots(rows):
    a=[[v%p for v in r] for r in rows]
    sel=[]
    for j in range(24):
        i=len(sel)
        k=next((k for k in range(i,len(a)) if a[k][j]),None)
        if k is None:continue
        a[i],a[k]=a[k],a[i]
        b=pow(a[i][j],-1,p)
        a[i]=[v*b%p for v in a[i]]
        for h in range(i+1,len(a)):
            a[h]=[(v-a[h][j]*w)%p for v,w in zip(a[h],a[i])]
        sel.append(j)
    return sel
rows=[[X[i][j] if k==i else 0 for i in range(8) for j in range(3)] for k in range(8)]
for d,rank in [(1,11),(2,16),(3,20)]:
    for a in combinations_with_replacement(range(3),d):
        rows.append([sum(prod(x[q] for t,q in enumerate(a) if t!=r)
                         for r,m in enumerate(a) if m==j) for x in X for j in range(3)])
    cols=pivots(rows)
    print(d,len(cols),cols)
    assert len(cols)==rank
