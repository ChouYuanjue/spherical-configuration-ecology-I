"""Enumerate linear triple systems on 7 vertices up to vertex isomorphism.
Test edge automorphisms preserving the circuits of sizes 3 and 6.
"""
import itertools as it, json, networkx as nx
from pathlib import Path
V=tuple(range(7)); E=list(it.combinations(V,2)); T=list(it.combinations(V,3)); EI={e:i for i,e in enumerate(E)}; Q=list(it.combinations(V,4))
def ig(P):
 g=nx.Graph();g.add_nodes_from(V,color=0)
 for i,t in enumerate(P,7):
  g.add_node(i,color=1);g.add_edges_from((i,j) for j in t)
 return g
def hgraph(P):
 g=nx.Graph();g.add_nodes_from(range(21),color=0);h=21
 for t in P:
  g.add_node(h,color=3);g.add_edges_from((h,EI[e]) for e in it.combinations(t,2));h+=1
 for q in Q:
  if any(set(t)<=set(q) for t in P):continue
  g.add_node(h,color=6);g.add_edges_from((h,EI[e]) for e in it.combinations(q,2));h+=1
 return g
match=lambda a,b:a['color']==b['color']
levels=[[()]]
for n in range(1,8):
 reps=[]; graphs=[]
 for p in levels[-1]:
  for t in T:
   if any(len(set(t)&set(u))>1 for u in p):continue
   pp=tuple(sorted(p+(t,)));gg=ig(pp);key=tuple(sorted(dict(gg.degree()).values()))
   if any(k==key and nx.is_isomorphic(gg,h,node_match=match) for k,h in graphs):continue
   reps.append(pp);graphs.append((key,gg))
 levels.append(reps)
 print('level',n,'classes',len(reps),flush=True)
res=[]
stars={frozenset(i for i,e in enumerate(E) if v in e) for v in V}
for lev in levels:
 for p in lev:
  gg=ig(p);hh=hgraph(p);va=sum(1 for _ in nx.algorithms.isomorphism.GraphMatcher(gg,gg,node_match=match).isomorphisms_iter())
  ma=0;extra=None
  # Complete 21-node co-incidence graph; any hypergraph automorphism preserves it.
  blocks={k:{frozenset(hh.neighbors(v)) for v in hh if hh.nodes[v]['color']==k} for k in (3,6)}
  cc=nx.Graph();cc.add_nodes_from(range(21))
  for i,j in it.combinations(range(21),2):
   cc.add_edge(i,j,color=tuple(sum(i in b and j in b for b in blocks[k]) for k in (3,6)))
  for m in nx.algorithms.isomorphism.GraphMatcher(cc,cc,edge_match=match).isomorphisms_iter():
   if any(frozenset(m[i] for i in b) not in blocks[k] for k in (3,6) for b in blocks[k]):continue
   ma+=1
   if any(frozenset(m[i] for i in st) not in stars for st in stars):
    extra=[m[i] for i in range(21)];break
  if extra is None:assert ma==va
  res.append(dict(triples=p,vertex_automorphisms=va,enumerated_edge_automorphisms=ma,extra_edge_automorphism=extra))
  print('type',p,'va',va,'ma',ma,'extra',extra is not None,flush=True)
(Path(__file__).parent/'rigidity_double40.json').write_text(json.dumps(dict(level_counts=list(map(len,levels)),types=res),indent=2))
