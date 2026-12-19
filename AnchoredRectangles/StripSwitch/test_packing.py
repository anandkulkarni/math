from packing import *
from examples import case,test
from random import Random
from itertools import product
rng=Random(703616)
counts=dict(ordinary=0,perturbations=0,switches=0,boxes=0)
def check(P,force=False):
    P=list(P)
    stats=dict.fromkeys(counts,0)
    if force:
        rects=recurse(P,stats,exercise=True)
        require(len(rects)==len(set((x,y) for x,y,_,_ in rects)))
        bypoint={(x,y):(x,y,X,Y) for x,y,X,Y in rects}
        rects=[bypoint.get(p,(*p,*p)) for p in P]
    else:
        rects=solve(P,stats)
    verify(P,rects)
    for k,v in stats.items():counts[k]+=v

grid=list(product([F(0),F(1,2),F(1)],repeat=2))
for mask in range(256):
    check([origin]+[p for i,p in enumerate(grid[1:]) if mask>>i&1])
print('All 256 subsets of the 3 by 3 grid containing the origin passed.',flush=True)
for i in range(1500):
    N=rng.choice([5,10,19,107,100000])
    S={origin}
    for _ in range(1+i%31):
        S.add((F(rng.randrange(N+1),N),F(rng.randrange(N+1),N)))
    check(S)
print('1500 ordinary random tests passed.',counts,flush=True)
for i in range(500):
    S,p=case(F(i%140,1000),F(1,10**rng.randrange(5,10)),i%2)
    for j in range(i%19):
        while True:
            x,y=(F(rng.randrange(1,10**7),10**7) for a in range(2))
            if p!=origin and rng.randrange(2):
                x,y=p[0]*x,p[1]*y
            else:
                x,y=F(1,4)+3*x/4,F(1,4)+3*y/4
            if all(x!=u and y!=v and x+y!=u+v for u,v in S):break
        S.add((x,y))
    test(S,p,True)
    check(S,True)
print('500 cases forced through the alternative branch passed.',counts,flush=True)
