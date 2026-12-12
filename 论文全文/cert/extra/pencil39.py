"""Exact finite counting bound for a trace-zero symmetric rank-two pencil.
No geometric solving. Used in the analytical proof of minimum 11 repeated edges.
"""
from math import comb
from functools import lru_cache
from pathlib import Path
import json
P=Path(__file__).parent
@lru_cache(None)
def best(n,g):
 if n==0:return 0
 if g<=0:return -100
 return max(k*k//4+best(n-k,g) for k in range(1,min(n,g)+1))
rows=[];small=[]
for a in range(3,8):
 for b in range(8-a):
  if a+b<6:continue
  for z in range(a+1):
   m=a+b-z
   if m<5:continue
   zeros=comb(z,2)+best(a-z,m-3);e=a*b+comb(a,2)-zeros
   row=dict(a=a,b=b,z=z,m=m,union_edge_lower=e,zero_upper=zeros);rows.append(row)
   if e<=10:small.append(row)
assert small==[dict(a=3,b=3,z=0,m=6,union_edge_lower=10,zero_upper=2)]
(P/'pencil39.json').write_text(json.dumps(dict(all=rows,small=small),indent=2));print(len(rows),'parameter cases; unique <=10 case',small)
