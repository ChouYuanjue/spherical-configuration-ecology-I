"""Finite upper bounds on tangent motions fixing singleton edges, no generic position.
All 7-point configurations with no parallel pair, no coplanar quadruple.
"""
import networkx as nx,itertools as it,json,collections,time
from pathlib import Path
P=Path(__file__).parent
n=7;V=range(n);E=list(it.combinations(V,2));T=list(it.combinations(V,3));TM={sum(1<<i for i in a):j for j,a in enumerate(T)}
# enumerate all inclusion-maximal partial Steiner triple systems (overcover real coplanar triples)
G=nx.Graph();G.add_nodes_from(range(len(T)));G.add_edges_from((i,j) for i,j in it.combinations(range(len(T)),2) if len(set(T[i])&set(T[j]))<=1)
patterns=sorted(sum(1<<i for i in c) for c in nx.find_cliques(G));assert len(patterns)==450

def bound(R,patterns):
 K=nx.complement(R);nbr=[sum(1<<j for j in K[i]) for i in V]
 # Precompute all order extensions and worst case costs, with uncertain degree-2 constraints.
 nxt=[[] for _ in range(1<<n)]
 for m in range(1<<n):
  if m.bit_count()<2:continue
  for i in V:
   if m>>i&1:continue
   a=m&nbr[i];k=a.bit_count();mask=(1<<TM[a|1<<i]) if k==2 else 0
   nxt[m].append((m|1<<i,max(0,2-k),mask))
 seeds=[(1<<i)|(1<<j) for i,j in K.edges]
 def dp(p):
  d=[99]*(1<<n)
  for m in seeds:d[m]=0
  for m in range(1<<n):
   if d[m]>=99:continue
   for s,c,b in nxt[m]:
    z=d[m]+c+bool(p&b)
    if z<d[s]:d[s]=z
  return d[-1]
 worst=dp((1<<35)-1)
 if worst<=2:return worst,0,0
 vals=[dp(p) for p in patterns];w=max(vals);return w,vals.count(w),patterns[vals.index(w)]

def main():
 stats=collections.Counter();bad=[];t=time.monotonic()
 for R in nx.graph_atlas_g():
  if len(R)!=7 or R.number_of_edges()>10:continue
  e=R.number_of_edges();w,c,p=bound(R,patterns);stats[e,w]+=1
  if w>=3:bad.append(dict(edges=sorted(R.edges),n=e,bound=w,worst_patterns=c,pattern=[T[j] for j in range(35) if p>>j&1],degrees=sorted(dict(R.degree()).values())))
 print('time',time.monotonic()-t,'maximal patterns',len(patterns));print('stats',sorted(stats.items()));print('bad <=8',sum(a['n']<=8 for a in bad));
 for a in bad:
  if a['n']<=8:print(a)
 (P/'rigid39.json').write_text(json.dumps(dict(patterns=len(patterns),stats=[[e,w,c] for (e,w),c in sorted(stats.items())],bad=bad),indent=2))
if __name__=='__main__':main()
