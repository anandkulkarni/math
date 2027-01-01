"""Build all fixed patches with <=6 cells (translations identified).
Construct four dominating sets from the edge directions and check the proof
on the actual lattice graphs. Discard shapes with holes by Euler's test."""
from collections import defaultdict
def graph(S):
    d=defaultdict(dict)
    for x,y in S:
        v=[(2*x+y+u,3*y+w) for u,w in ((0,-2),(1,-1),(1,1),(0,2),(-1,1),(-1,-1))]
        for i,(a,b) in enumerate(zip(v,v[1:]+v[:1])):
            d[a][b]=d[b][a]=i%3+1
    return d
def test(S):
    d=graph(S)
    m=sum(map(len,d.values()))//2
    if m+1-len(d)!=len(S):return 0
    root=min(d)
    C={root:0}
    q=[root]
    for x in q:
        for y,e in d[x].items():
            if y not in C:q.append(y)
            assert C.setdefault(y,C[x]^e)==C[x]^e
    D=[{v for v in d if C[v]==i} for i in range(4)]
    U={v for v in d if len(d[v])==2}
    b=len(U)
    pairs=0
    while U:
        x=min(U,key=lambda v:len(U.intersection(d[v])))
        U.remove(x)
        i=C[x]^(6-sum(d[x].values()))
        A=U.intersection(d[x])
        if A:
            y=min(A)
            U.remove(y)
            assert i==C[y]^(6-sum(d[y].values()))
            pairs+=1
        D[i].add(x)
    assert pairs>=3
    assert all(all(A.intersection({x,*d[x]}) for x in d) for A in D)
    assert sum(map(len,D))==len(d)+b-pairs
    assert 2*min(map(len,D))+2*len(S)<=m
    return 1
def norm(S):
    i,j=min(S)
    return frozenset((x-i,y-j) for x,y in S)
patches={frozenset({(0,0)})}
for h in range(1,7):
    print(h,sum(map(test,patches)))
    patches={norm(S|{(x+u,y+v)}) for S in patches for x,y in S
        for u,v in ((1,0),(0,1),(-1,1),(-1,0),(0,-1),(1,-1)) if (x+u,y+v) not in S}

# Four-cell zigzag. Every neighbourhood in this packing must be hit.
d=graph([(0,0),(1,0),(2,-1),(3,-1)])
centres=[(0,-2),(0,2),(3,1),(2,-4),(5,-5),(5,-1)]
stars=[{v,*d[v]} for v in centres]
assert set.union(*stars)==set(d) and sum(map(len,stars))==len(d)==18
assert sum(len(d[v])==2 for v in d)==12
print('Sharpness witness: six disjoint closed neighbourhoods')
