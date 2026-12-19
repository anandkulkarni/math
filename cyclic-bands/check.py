"""Independent exact graph search. Stock Python 3.10+."""
from collections import Counter

def build(cycle):
    n = 8 if cycle else 7
    labels = [f'b{i+1}' for i in range(n)]
    pairs = []
    for i in range(n if cycle else n-1):
        for a in 'ac':
            if not cycle and (a,i+1) in [('c',3),('a',4)]:
                continue
            k = len(labels)
            labels.append(a+str(i+1))
            for j in [i,(i+1)%n]:
                pairs.append((k,j) if a=='a' else (j,k))
    below = [0]*len(labels)
    for i,j in pairs:
        below[j] |= 1<<i
    for k,b in enumerate(below):
        for i,mask in enumerate(below):
            if (mask>>k)&1: below[i] |= b
    assert all(not (b>>i)&1 for i,b in enumerate(below))
    nbr = [b | sum(1<<j for j,d in enumerate(below) if (d>>i)&1)
           for i,b in enumerate(below)]
    return labels,below,nbr

def vertices(below,nbr):
    def rec(available,chosen):
        if not available:
            yield chosen
            return
        v = available.bit_length()-1
        tail = available ^ (1<<v)
        yield from rec(tail,chosen)
        yield from rec(tail & ~nbr[v],chosen | (1<<v))
    X = list(rec((1<<len(nbr))-1,0))
    Y = []
    for a in X:
        mask = a
        for i,b in enumerate(below):
            if (a>>i)&1: mask |= b
        Y.append(mask)
    assert len(set(Y))==len(X)
    return X, Y

def connectivity(nbr):
    tables = []
    for ofs in range(0,len(nbr),8):
        t = [0]
        for b in nbr[ofs:ofs+8]:
            t += [x | b for x in t]
        tables.append(t)
    s,t,u = tables
    def connected(mask):
        x = mask & -mask
        while x != mask:
            y = x | (mask & (s[x&255] | t[(x>>8)&255] | u[x>>16]))
            if x==y: return False
            x = y
        return mask != 0
    return connected

def edges(V,con,ideal):
    adj = [[] for _ in V]
    for i,a in enumerate(V):
        for j in range(i):
            b = V[j]
            if ideal and a&b not in (a,b): continue
            if con(a^b):
                adj[i].append(j)
                adj[j].append(i)
    return adj

def stats(adj,goal):
    # Closed balls of radius r grow by union over closed neighborhoods.
    N = len(adj)
    balls = [1<<i for i in range(N)]
    full = (1<<N)-1
    first = [None]*N
    for r in range(1,goal+1):
        new = []
        for i,hood in enumerate(adj):
            b = balls[i]
            for j in hood:
                b |= balls[j]
                if b == full: break
            if b==full and first[i] is None: first[i]=r
            new.append(b)
        balls = new
    assert None not in first and max(first)==goal
    print(f'  vertices {N}, edges {sum(map(len,adj))//2}, eccentricities {dict(sorted(Counter(first).items()))}',flush=True)

def main(cycle):
    labels,below,nbr=build(cycle)
    print('Point order:',*labels,flush=True)
    con=connectivity(nbr)
    assert con((1<<len(labels))-1)
    X,Y=vertices(below,nbr)
    for V,ideal,goal in [(Y,True,8 if cycle else 7),(X,False,5)]:
        print('Order' if ideal else 'Chain',flush=True)
        adj=edges(V,con,ideal)
        stats(adj,goal)
        if not ideal:
            target = [1,2,4,5,7] if cycle else [1,3,4,5,7]
            j=V.index(sum(1<<(i-1) for i in target))
            seen = curr = {V.index(0)}
            layers = [1]
            while j not in seen:
                curr = {y for x in curr for y in adj[x]}-seen
                assert curr
                layers.append(len(curr))
                seen = seen|curr
            assert len(layers)==6
            print('  From empty to b indices',target,': layer sizes',layers)
if __name__=='__main__':
    for cycle in (False,True): main(cycle)
