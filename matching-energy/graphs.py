"""Independent exact small graph audit. Enumerate unlabelled rooted trees and
cycles of trees modulo the dihedral action. Count matchings by vertex deletion
on the resulting adjacency masks, without the fork decomposition."""
from functools import lru_cache
from math import comb

@lru_cache(None)
def trees(n):
    if n==1:return ((),)
    def rec(need,low):
        if not need:
            yield ()
            return
        for size in range(low[0],need+1):
            for j,t in enumerate(trees(size)):
                if (size,j)>=low:
                    for w in rec(need-size,(size,j)):yield (t,)+w
    return tuple(rec(n-1,(1,0)))
def cycles(n,h):
    if not h:
        if not n:yield ()
        return
    for size in range(1,n-h+2):
        for w in cycles(n-size,h-1):
            for t in trees(size):yield (t,)+w
def canonical(w):
    return all(w<=v[j:]+v[:j] for v in (w,w[::-1]) for j in range(len(v)))
def polynomial(w):
    neighbors=[]
    def join(i,j):
        neighbors[i]|=1<<j
        neighbors[j]|=1<<i
    def add(t):
        i=len(neighbors)
        neighbors.append(0)
        for q in t:join(i,add(q))
        return i
    ring=list(map(add,w))
    for j,x in enumerate(ring):join(x,ring[j-1])
    @lru_cache(None)
    def match(S):
        if not S:return (1,)
        bit=S&-S
        i=bit.bit_length()-1
        T=S-bit
        p=list(match(T))
        if S.bit_count()%2==0:p.append(0)
        U=T & neighbors[i]
        while U:
            b=U&-U
            U-=b
            for j,m in enumerate(match(T-b)):p[j+1]+=m
        return tuple(p)
    result=match((1<<len(neighbors))-1)
    match.cache_clear()
    return result
def line(t):return not t or (len(t)==1 and line(t[0]))
for n in range(7,14,2):
    p=lambda j:comb(n-6-j,j) if 0<=2*j<=n-6 else 0
    H=[comb(n-k,k)+p(k-1)+2*p(k-2)+p(k-3) for k in range(n//2+1)]
    total=0
    previous=None
    for h in range(3,n+1,2):
        distinguished=[]
        for w in cycles(n,h):
            if not canonical(w):continue
            total+=1
            M=polynomial(w)
            assert len(M)==len(H) and M[1]==n
            if sum(bool(t) for t in w)<=1 and all(map(line,w)):
                distinguished.append(M)
            else:
                assert all(x<=y for x,y in zip(M,H)),(w,M,H)
        assert len(distinguished)==1
        M=distinguished[0]
        if previous:
            assert M!=previous and all(x>=y for x,y in zip(M,previous))
        previous=M
    print(n,total,'odd-unicyclic isomorphism classes')
