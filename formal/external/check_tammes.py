"""Small contact-graph enumeration for Tammes.md. No third-party packages.
This program checks only the discrete and stated rational subclaims.
"""
from fractions import Fraction as Q
from itertools import combinations as pairs
from collections import Counter
import sys

REPS = {
    '6A': '123 024 015 045 135 234',
    '7A': '1234 0235 0145 016 026 126 345',
    '7B': '1234 025 016 045 036 136 245',
    '8A': '1234 0235 0146 0157 0267 1367 2457 3456',
    '8B': '1234 0235 0146 0157 0267 1367 245 345',
    '8C': '1234 0235 0145 0167 026 127 347 356',
    '8D': '1234 0235 0146 0157 027 136 257 346',
    '8E': '1245 0246 0157 4567 013 023 137 236',
    '8F': '1456 0457 3467 2567 012 013 023 123',
    '8G': '1234 0235 016 017 067 167 245 345',
    '8H': '1234 0256 017 045 037 136 157 246',
    '8I': '2345 2367 014 015 026 037 147 156',
    '8J': '2345 2367 014 016 027 067 135 145',
    '8K': '123 024 015 046 137 267 357 456',
    '8L': '123 045 046 056 127 137 237 456',
    '8M': '123 045 046 057 127 136 257 346',
}
def require(cond, label):
    if not cond:
        raise ValueError(str(label))

def generate(n):
    """Degree 4 first. Within equal prefix columns, the selected ones come first."""
    for k in range(n+1):
        if (n-k)%2:
            continue
        d = [4]*k+[3]*(n-k)
        A = [set() for _ in range(n)]
        def extend(i):
            if i == n:
                yield [s.copy() for s in A]
                return
            free = [j for j in range(i+1,n) if len(A[j]) < d[j]]
            for cols in pairs(free,d[i]-len(A[i])):
                if any(j-1 > i and j-1 not in cols and d[j]==d[j-1]
                       and A[j]==A[j-1] for j in cols):
                    continue
                for j in cols:
                    A[j].add(i)
                    A[i].add(j)
                if (all(len(A[x]&A[y])<=2 for x,y in pairs(range(n),2))
                    and all(sum(y in A[x] for x,y in pairs(A[v],2))
                            <= (1 if d[v]==3 else 3) for v in range(n))):
                    yield from extend(i+1)
                for j in cols:
                    A[j].remove(i)
                    A[i].remove(j)
        yield from extend(0)

def inspect(A):
    links = []
    for v,N in enumerate(A):
        # Mark adjacent neighbors and neighbors belonging to an induced square at v.
        P = {frozenset((i,j)) for i,j in pairs(N,2)
             if j in A[i] or bool((A[i]&A[j])-N-{v})}
        if any(sum(i in p for p in P)>2 for i in N):
            return None
        if len(N)==4 and any(all(frozenset(p) in P for p in pairs(T,2))
                             for T in pairs(N,3)):
            return None
        links.append(P)
    squares = []
    for i,j in pairs(range(len(A)),2):
        if j not in A[i] and len(A[i]&A[j])==2:
            k,l = sorted(A[i]&A[j])
            if i<k and l not in A[k]:
                squares.append((i,k,j,l))
    tri = [sum(j in A[i] for i,j in pairs(N,2)) for N in A]
    return tri,squares,links

def parse(raw):
    return [set(map(int,block)) for block in raw.split()]

def isom(A,B):
    """Return an explicit bijection from A onto B, if one exists."""
    n = len(A)
    if list(map(len,A))!=list(map(len,B)):
        return
    def rec(f):
        i=len(f)
        if i==n:
            return tuple(f)
        for j in range(n):
            if j not in f and len(A[i])==len(B[j]) and all(
                    ((k in A[i])==(l in B[j])) for k,l in enumerate(f)):
                ok = rec(f+[j])
                if ok:
                    return ok
    return rec([])

def run():
    counts=Counter()
    examples={label:parse(row) for label,row in REPS.items()}
    for name,A in examples.items():
        require(all(i not in N and all(i in A[j] for j in N) for i,N in enumerate(A)),name)
    for n in range(4,9):
        num=0
        for A in generate(n):
            if not inspect(A):
                continue
            num+=1
            hits=[(name,b) for name,B in examples.items() if (b:=isom(A,B))]
            require(len(hits)==1, (A,hits))
            label,bij=hits[0]
            B=examples[label]
            require(sorted(bij)==list(range(n)),A)
            require(all({bij[j] for j in A[i]}==B[bij[i]] for i in range(n)),A)
            counts[label]+=1
            if '--witness' in sys.argv:
                print(' '.join(''.join(map(str,sorted(x))) for x in A),
                      '->',label,''.join(map(str,bij)))
        require(num==[0,0,0,0,0,0,2,3,57][n],n)
    require(set(counts)==set(examples),'missing representative')
    for label,A in examples.items():
        tri,squares,links=inspect(A)
        missing = [len(a)-len(P) for a,P in zip(A,links)]
        print(label, str(counts[label]).rjust(2), REPS[label],
              'T=' + ''.join(map(str,tri)), 'U='+''.join(map(str,missing)),
              ' '.join(''.join(map(str,s)) for s in squares))
    for label,cycle in [('8H','34765'),('8K','20365')]:
        A=examples[label]
        links=inspect(A)[-1]
        seq=list(map(int,cycle))
        for i,v in enumerate(seq):
            x,y=seq[i-1],seq[(i+1)%5]
            require({x,y}<=A[v] and frozenset((x,y)) not in links[v],label)
    perm=[6,3,0,4,2,5,1]  # original paper labels -> 7A
    contacts=[(0,1),(0,3),(0,5),(1,2),(2,3),(3,4),(4,5),(5,6),(1,6),(2,4),(4,6),(2,6)]
    require(all(perm[y] in examples['7A'][perm[x]] for x,y in contacts),'7A letters')
    seq=[0,1,3,5,7,6,4,2]
    require(all(((j-i)%8 in (1,2,6,7))==(seq[j] in examples['8A'][seq[i]])
                for i in range(8) for j in range(8)),'8A letters')
    a,t=Q(3,4),Q(57,250)
    require(8*((2*a-t)/3-a*a*t)-(1+a)**2*(1-t)==Q(7,4000),'cubic bound')
    require(Q(250,631)>Q(193,307)**2,'7B bound')
    print('PASS 62 labeled candidates, 16 representatives, both labelings and rational checks')

if __name__=='__main__':
    run()
