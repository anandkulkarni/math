"""Symbolic verification of the free T clumsy packing classification.

Run with Python 3.9+ and no dependencies. No I/O except standard output.
See Miller, O'Connor and Shank, arXiv:2203.06675, Question 4.4.

Coordinates are zero based, y increasing downward. Only quarter turns are
allowed. A tile is a pair of closed integer segments through its anchor.
Every parameter family is written using independent integers u,v >= 0.
A tuple (c,s,t) denotes the affine form c+s*u+t*v. Componentwise
comparison proves an inequality simultaneously for that whole family.

The lower verifier derives a contradiction from necessary conditions for
a maximal packing of k tiles. Its propagation need not decide arbitrary
linear systems. Failure to prove any branch aborts the verification.
The upper verifier checks explicit families by a different method, using
critical coordinates and elimination of the two parameters. Finally an
independent finite check enumerates actual cell sets for small instances.
"""
from functools import lru_cache
from itertools import product

Z = (0, 0, 0)
E = (1, 0, 0)


def add(*vs):
    return tuple(map(sum, zip(*vs)))


def neg(v):
    return tuple(-x for x in v)


def sub(v, w):
    return add(v, neg(w))


def le(v, w):
    return all(x <= y for x, y in zip(v, w))


def refute(a, b, O):
    """Exclude the multiset O of orientations. Return the proof leaf count."""
    N = add(a, a, b)

    def turn(r):
        l, h, d, u = r
        return neg(u), neg(d), l, h

    def shape(o):
        segments = [(neg(a), a, Z, Z), (Z, Z, Z, b)]
        for _ in range(o):
            segments = list(map(turn, segments))
        return segments

    def board(o):
        # One segment has extent zero along each axis, making these pairs
        # componentwise comparable. Verify this before choosing the extrema.
        r, s = shape(o)
        check(all(le(x, y) or le(y, x) for x, y in zip(r, s)))
        return tuple(sub(N, max(x, y)) if h % 2 else neg(min(x, y))
                     for h, (x, y) in enumerate(zip(r, s)))

    def avoid(i, j):
        # Forbidden rectangles for the displacement of anchor j from i.
        return [tuple(sub(r[h], s[h ^ 1]) for h in range(4))
                for r in shape(i) for s in shape(j)]

    def covers(r, s):
        return all(x is None or
                   (y is not None and (le(x, y) if h % 2 == 0 else le(y, x)))
                   for h, (x, y) in enumerate(zip(r, s)))

    @lru_cache(None)
    def escape(i, j):
        """Produce boxes of sufficient conditions for tile j to miss tile i.

        Intersect with one exterior half-plane for each forbidden rectangle.
        A missing bound is None. Dropping incomparable or two-sided boxes can
        only weaken the necessary conditions, which is safe for a refutation.
        """
        boxes = [(None,) * 4]
        for obstacle in avoid(i, j):
            kept = []
            for r in boxes:
                for h in range(4):
                    x = add(obstacle[h ^ 1], neg(E) if h % 2 else E)
                    w = list(r)
                    if w[h] is None or (le(x, w[h]) if h % 2 else le(w[h], x)):
                        w[h] = x
                    elif not (le(w[h], x) if h % 2 else le(x, w[h])):
                        continue
                    if w[h ^ 1] is not None or any(covers(v, w) for v in kept):
                        continue
                    kept = [v for v in kept if not covers(w, v)] + [tuple(w)]
            boxes = kept
        return boxes

    # Literal (p,q,d) encodes X_p - X_q <= d. Tile i owns indices 2i and
    # 2i+1. Tile 0 supplies the coordinate origins. Each clause is an OR.
    def lit(i, j, h, v):
        return 2*i + h//2, 2*j + h//2, v

    def flip(L):
        p, q, v = L
        return q, p, sub(neg(v), E)

    clauses = []
    for i, o in enumerate(O, 1):
        for h, v in enumerate(board(o)):
            clauses.append([lit(i, 0, h, v) if h % 2 else lit(0, i, h, neg(v))])
        for j in range(1, i):
            for r in avoid(o, O[j-1]):
                clauses.append([lit(i, j, h, sub(neg(v), E)) if h % 2
                                else lit(j, i, h, sub(v, E))
                                for h, v in enumerate(r)])
    for o in range(4):
        for boxes in product(*(escape(p, o) for p in O)):
            regions = (board(o),) + boxes
            # A common integer point would extend the packing. Some lower
            # bound on one axis must exceed some upper bound on that axis.
            clauses.append([lit(j, i, h, sub(sub(r[h], s[h+1]), E))
                            for h in (0, 2)
                            for i, r in enumerate(regions) if r[h] is not None
                            for j, s in enumerate(regions) if s[h+1] is not None])

    D = range(2*len(O) + 2)
    graph = {(i, j): [Z] if i == j else [] for i in D for j in D}

    def known(G, L):
        p, q, v = L
        return any(le(w, v) for w in G[p, q])

    def assume(G, L):
        # Compose the new bound with existing paths on either side.
        p, q, v = L
        F = G.copy()
        for i, j in product(D, D):
            for x, y in product(G[i, p], G[q, j]):
                w = add(x, v, y)
                if i == j:
                    if le(w, neg(E)):
                        return None  # 0 <= -1
                elif not known(F, (i, j, w)):
                    F[i, j] = [z for z in F[i, j] if not le(w, z)] + [w]
        return F

    def prove(G, C):
        if G is None:
            return 1
        H = []
        for clause in C:
            if any(known(G, x) for x in clause):
                continue
            R = [x for x in clause if not known(G, flip(x))]
            if not R:
                return 1
            if len(R) > 1:
                H.append(R)
            else:
                G = assume(G, R[0])
                if G is None:
                    return 1
        if not H:
            raise ValueError(('inconclusive', a, b, O))
        if len(H) < len(C):
            return prove(G, H)
        x = min(H, key=len)[0]
        return prove(assume(G, x), H) + prove(assume(G, flip(x)), H)

    return prove(graph, clauses)


def lower():
    """Match the terminal contradiction counts in the certificate table."""
    cases = {1: ['0'], 2: ['00', '01', '02'],
             3: ['000', '001', '002', '003', '012']}

    # Rotations of these multisets must exhaust every orientation list.
    for k, reps in cases.items():
        orbits = {tuple(sorted((int(o) + r) % 4 for o in rep))
                  for rep in reps for r in range(4)}
        check(orbits == {tuple(sorted(row)) for row in product(range(4), repeat=k)})

    for k, a, b, expected in [
        (1, (1,1,0), (1,0,1), [2]),
        (2, (3,3,1), (1,2,0), [2,2,3]),    # 3b <= 2a-2, odd b
        (2, (4,3,1), (2,2,0), [2,2,3]),    # even b
        (2, (2,1,1), (6,3,2), [10,5,13]),  # 2a+2 <= b <= 3a
        (2, (1,1,0), (6,4,1), [4,4,4]),    # b >= 4a+2
        (3, (4,2,1), (1,1,0), [12,2,16,2,5]),
        (3, (1,1,0), (9,6,1), [16,14,26,14,24]),
    ]:
        leaves = [refute(a, b, tuple(map(int, o))) for o in cases[k]]
        if leaves != expected:
            raise AssertionError((k, a, b, leaves, expected))
        print("k =", k, "a =", a, "b =", b, "leaves", leaves)


# An independent upper-bound check on each affine family.
class F(tuple):
    """c + s*u + t*v, written as F(c,s,t)."""
    def __new__(cls,c=0,s=0,t=0):
        return tuple.__new__(cls,(c,s,t))
    def __add__(self,x):
        return F(*add(self,x if isinstance(x,tuple) else F(x)))
    __radd__=__add__
    def __neg__(self):
        return F(*neg(self))
    def __sub__(self,x):
        return self+(-x)
    def __rsub__(self,x):
        return -self+x
    def __mul__(self,x):
        return F(*(i*x for i in self))
    __rmul__=__mul__


def check(condition):
    if not condition:
        raise AssertionError("Unproved geometry")


def possible(forms):
    # Sound infeasibility test for forms >= 0, u,v >= 0 over the reals.
    # Positive combinations that are uniformly negative refute the branch.
    forms=[f for f in forms if not le(Z,f)]
    if any(le(f,neg(E)) for f in forms):
        return False
    forms.extend((F(0,1,0),F(0,0,1)))
    for h in (2,1):
        pos=[f for f in forms if f[h]>0]
        minus=[f for f in forms if f[h]<0]
        forms=[f for f in forms if f[h]==0]
        for p in pos:
            for q in minus:
                f=p*(-q[h])+q*p[h]
                if le(f,neg(E)):
                    return False
                if not le(Z,f):
                    forms.append(f)
    return True


def covered(forms,tests):
    # tests is a sequence of rectangular membership conditions.
    if not possible(forms):
        return True
    if not tests:
        return False
    # If a point avoids this rectangle, at least one margin is <= -1.
    return all(covered(forms+[-m-1],tests[1:]) for m in tests[0])


def upper(a,b,tiles):
    n=2*a+b
    def shape(t):
        z=F()
        R=[(-a,a,z,z),(z,z,z,b)]
        for _ in range(t):
            R=[(-u,-d,l,h) for l,h,d,u in R]
        return R
    def translate(r,x,y):
        l,h,d,u=r
        return (l+x,h+x,d+y,u+y)
    placed=[]
    for t,x,y in tiles:
        new=[translate(r,F()+x,F()+y) for r in shape(t)]
        for l,h,d,u in new:
            check(all(le(Z,m) for m in (l,n-h,d,n-u)))
            for L,H,D,U in placed:
                check(not possible([H-l,h-L,U-d,u-D]))
        placed.extend(new)
    for t in range(4):
        S=shape(t)
        # Every anchor must keep both line segments inside the board.
        limits=[(-l,n-h,-d,n-u) for l,h,d,u in S]
        bad=[(L-h,H-l,D-u,U-d) for L,H,D,U in placed for l,h,d,u in S]
        # A lexicographically first legal extension would lie on the lower
        # board limit or immediately beyond a forbidden rectangle per axis.
        X={r[0] for r in limits}|{r[1]+1 for r in bad}
        Y={r[2] for r in limits}|{r[3]+1 for r in bad}
        for x,y in product(X,Y):
            def margins(r):
                l,h,d,u=r
                return (x-l,h-x,y-d,u-y)
            bounds=[m for r in limits for m in margins(r)]
            if any(le(f,neg(E)) for f in bounds):
                continue
            tests=[margins(r) for r in bad]
            if any(all(le(Z,m) for m in box) for box in tests):
                continue
            tests=[box for box in tests if not any(le(f,neg(E)) for f in box)]
            check(covered(bounds,tests))


def spin(n,x,y):
    return [(0,x,y),(1,n-y,x),(2,n-x,n-y),(3,y,n-x)]


def upper_t(u,v):
    a,b=2+3*u+v,1+2*u+v
    upper(a,b,[(0,a,b),(2,a+b,2*a)])
    a,b=1+u+v,1+2*u+v
    upper(a,b,[(0,b,a-1),(2,2*a,a+b)])
    a=1+u
    upper(a,2*a,[(0,a,2*a-1),(1,3*a+1,2*a)])
    upper(a,2*a+1,[(0,a,2*a),(0,3*a+1,2*a)])
    for a,b in ((1+u+v,4+4*u+3*v),(1+u+v,5+4*u+3*v)):
        upper(a,b,[(0,2*a,2*a),(2,b,b)])
    for a,b in ((3+3*u+2*v,1+2*u+v),(4+3*u+2*v,2+2*u+v)):
        upper(a,b,[(0,a+b,b),(0,a,2*b+1),(2,a+b,2*a)])
    a,b=2+u+v,6+3*u+2*v
    upper(a,b,[(0,b-a-2,2*a),(0,b-1,a),(0,b+a,2*a)])
    a=1+u+v
    for c in (6,7):
        b=c+5*u+4*v
        x=b-3*a-2
        upper(a,b,[(0,x,2*a),(0,x+2*a+1,2*a),(2,b,b)])
    for c in (7,8):
        b=c+6*u+5*v
        upper(a,b,[(0,2*a,2*a),(0,4*a+1,2*a),(2,b,b)])
    a,b=4+2*u+v,1+u
    upper(a,b,spin(2*a+b,a,b-1))
    a,b=1+u,9+6*u+v
    upper(a,b,spin(2*a+b,a,a-1))


def finite(a, b):
    """Independent finite model using actual cell sets and no rectangles."""
    tile = {(x,0) for x in range(-a,a+1)}
    tile.update((0,y) for y in range(b+1))
    n = len(tile)
    placements = []
    for _ in range(4):
        for x,y in product(range(n),repeat=2):
            cells = {(x+i,y+j) for i,j in tile}
            if all(0<=i<n and 0<=j<n for i,j in cells):
                placements.append(cells)
        tile = {(-y,x) for x,y in tile}
    conflicts = [sum(1<<j for j,q in enumerate(placements)
                     if not p.isdisjoint(q)) for p in placements]

    def find(free, left):
        if not free:
            return True
        if not left:
            return False
        # Any extension to a maximal packing must hit the first free tile.
        pivot = (free & -free).bit_length()-1
        choices = conflicts[pivot] & free
        while choices:
            i = (choices & -choices).bit_length()-1
            if find(free & ~conflicts[i],left-1):
                return True
            choices &= choices-1
        return False

    return next(k for k in range(1,5) if find((1<<len(placements))-1,k))


def small():
    count = 0
    for a in range(1,5):
        for b in range(1,11):
            if (3*b>=2*a-1 and b<=2*a+1) or 3*a+1<=b<=4*a+1:
                k = 2
            elif 2*b>=a-1 and b<=6*a+2:
                k = 3
            else:
                k = 4
            check(finite(a,b)==k)
            count += 1
    check(count == 40)
    print(count, "independent finite checks passed")


if __name__ == "__main__":
    lower()
    upper_t(F(0,1), F(0,0,1))
    print("All symbolic lower and upper checks passed")
    small()
