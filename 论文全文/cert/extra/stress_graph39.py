"""Refine singleton rigidity bounds for 9/10 repeated edges. No coordinate solving."""
from rigid39 import *
D=json.load(open(P/'rigid39.json'))['bad']
def costs(R,p,fixpair=False):
 nbr=[sum(1<<j for j in R[i]) for i in V];d=[99]*(1<<n)
 if fixpair:
  for i,j in R.edges:d[(1<<i)|(1<<j)]=0
 else:d[0]=0
 for m in range(1<<n):
  if d[m]==99:continue
  for i in V:
   if m>>i&1:continue
   a=m&nbr[i];k=a.bit_count();z=max(0,2-k)+(k==2 and bool(p&(1<<TM[a|1<<i])))
   s=m|1<<i;d[s]=min(d[s],d[m]+z)
 return d[-1]
def prune(R,p):
 Q=R.copy()
 while True:
  rm=[]
  for i in Q:
   ns=list(Q[i]);k=len(ns)
   if k==1 or k==2 and not (p&(1<<TM[sum(1<<j for j in [i,*ns])])):rm.extend((i,j) for j in ns)
  if not rm:return Q
  Q.remove_edges_from(rm)
def kdim(C,p):
 # rank X on component; rank >=3 if >=4; on 3 test coplanarity
 r=len(C)
 if r<=2:return 0
 rank=3 if r>=4 or not (p&(1<<TM[sum(1<<i for i in C)])) else 2
 z=r-rank;return z*(z+1)//2

def main():
 counts=collections.Counter();out=[]
 for idx,a in enumerate(D):
  R=nx.Graph();R.add_nodes_from(V);R.add_edges_from(a['edges']);K=nx.complement(R);e=a['n'];remain=[]
  for p in patterns:
   if costs(K,p,True)<3:continue
   counts[e,'initial']+=1;Q=prune(R,p)
   # Stress support lies in Q. Bound tracezero space by component kernel dims and row constraint rank.
   b0=max(0,sum(kdim(c,p) for c in nx.connected_components(Q))-1)
   # rank J_Q >= 14 - incremental free coordinates. Difference stress subset, no trace subtraction unless from full block upper.
   b1=Q.number_of_edges()-(14-costs(Q,p))
   b=min(b0,b1)
   if b<2:counts[e,'excluded']+=1;continue
   remain.append(dict(triples=[T[j] for j in range(35) if p>>j&1],Q=sorted(Q.edges),bound=b))
  if remain:out.append(dict(index=idx,n=e,edges=a['edges'],remain=remain));counts[e,'types']+=1;counts[e,'remaining']+=len(remain)
 print(sorted(counts.items()));print('remaining types',[(a['index'],a['n'],len(a['remain'])) for a in out])
 (P/'stress_graph39.json').write_text(json.dumps(dict(counts=[[e,k,c] for (e,k),c in sorted(counts.items())],remaining=out),indent=2))
if __name__=='__main__':main()
