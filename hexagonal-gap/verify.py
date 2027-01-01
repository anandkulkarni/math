"""Vertex-by-vertex optimization on honeycomb coordinates, independent of the edge transfer."""
def graph(cells):
    d={}
    for x,y in cells:
        v=[(2*x+y+u,3*y+w) for u,w in ((0,-2),(1,-1),(1,1),(0,2),(-1,1),(-1,-1))]
        for a,b in zip(v,v[1:]+v[:1]):
            d.setdefault(a,set()).add(b)
            d.setdefault(b,set()).add(a)
    return d
def solve(cells,indep):
    d=graph(cells)
    order=min([sorted(d),sorted(d,key=lambda p:p[::-1])],key=lambda vs:max(max(abs(i-vs.index(u)) for u in d[v]) for i,v in enumerate(vs)))
    nb=[sum(1<<order.index(u) for u in d[v]) for v in order]
    # S records previous choices visible to the future, T records dominated vertices
    A={(0,0):0}
    liveprev=0
    for i,N in enumerate(nb):
        bit=1<<i
        future=-(bit<<1)
        live=0
        for m in nb[i+1:]: live|=m
        drop=(bit*2-1)&~live
        out={}
        for (s,t),w in A.items():
            for take in range(2):
                if take and indep and s&N:continue
                a,b,c=(s|bit,t|bit|N,w|bit) if take else (s,t,w)
                if drop & (liveprev|bit) & ~b:continue
                key=a&live,b&(live|future)
                if key not in out or c.bit_count()<out[key].bit_count():out[key]=c
        A=out
        liveprev=live
    w=min(A.values(),key=int.bit_count)
    W=[v for i,v in enumerate(order) if w>>i&1]
    assert all(v in W or d[v].intersection(W) for v in d)
    assert not indep or all(not d[v].intersection(W) for v in W)
    return len(W),W
def grid(n,m):return [(x-y//2,y) for y in range(m) for x in range(n)]
def chain(s):
    c=[(0,0),(1,0)]
    a=0
    for t in s:
        a=(a+t)%6
        u,v=[(1,0),(0,1),(-1,1),(-1,0),(0,-1),(1,-1)][a]
        c.append((c[-1][0]+u,c[-1][1]+v))
    return c
def gap(c):return [solve(c,i)[0] for i in range(2)]

w=(-1,0,-1,0,0,1,-1,1,1)
for j in range(9):
    assert gap(chain((w*2)[j:j+6]))==[10,10]
assert gap(chain(w[:7]))==[11,12]
for j in range(1,5):
    cells=chain(w*j)
    assert len(graph(cells))==4*len(cells)+2
    answer=gap(cells)
    assert answer==[3+(21*j+1)//2,3+11*j]
    print(j,answer)
