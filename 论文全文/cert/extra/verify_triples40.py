"""Independent labelled count of all linear triple systems on seven vertices.
Validate completeness of the 14 isomorphism types by orbit-size sum.
"""
from itertools import combinations,permutations
from fractions import Fraction as F
from collections import Counter
from pathlib import Path
import json
P=Path(__file__).parent;data=json.loads((P/'rigidity_double40.json').read_text())
V=range(7); E=list(combinations(V,2)); T=list(combinations(V,3)); eidx={e:i for i,e in enumerate(E)}
M=[sum(1<<eidx[e] for e in combinations(t,2)) for t in T]
c=Counter()
def rec(i,used,k):
 c[k]+=1
 for j in range(i,len(T)):
  if not used&M[j]:rec(j+1,used|M[j],k+1)
rec(0,0,0)
# independently check distinct orbits and vertex automorphism order by literal relabellings
orbits=set();d=Counter();perms=list(permutations(V))
for r in data['types']:
 t=tuple(tuple(x) for x in r['triples']);
 orb={tuple(sorted(tuple(sorted(p[i] for i in e)) for e in t)) for p in perms}
 assert len(orb)*r['vertex_automorphisms']==5040
 assert not (orb&orbits);orbits.update(orb);d[len(t)]+=len(orb)
 assert r['extra_edge_automorphism'] is None
 assert r['enumerated_edge_automorphisms']==r['vertex_automorphisms']
assert c==d
print('labelled counts',dict(sorted(c.items())), 'total',sum(c.values()))
print('all 14 orbit classes complete, distinct; edge automorphism orders equal vertex orders (from main test)')
(P/'verify_triples40.json').write_text(json.dumps(dict(labelled_counts=dict(sorted(c.items())),total=sum(c.values()),verified_representatives=len(data['types'])),indent=2))
