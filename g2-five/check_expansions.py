#!/usr/bin/env python3
"""Test selected cycle-join expansions with g_2 equal to 4 or 5.

This is a separate numerical check of the nonrevisiting theorem.
It is neither a census of small-g_2 spheres nor a step in the proof.
For every case below, keep only spherical interfaces on d+g_2-2 labels
containing the whole cycle, and expansions of minimum degree >= d+2.

Run with Python 3 using only the standard library.  The cycle is 0,...,m-1,
the remaining simplex labels are m,...,m+d-3, and the split labels are
u=m+d-2 and v=u+1.  A bit string lists the link facets in order (i,j),
first by the initial vertex i of the cycle edge, then by the omitted
simplex label j.  Bit 0 selects u and bit 1 selects v.

Only color exchange is quotiented out.  We check the distances by ordinary
BFS and all ordered pairs for nonrevisiting paths by a second BFS.
"""
from collections import Counter, defaultdict, deque
from itertools import combinations, product

# Each row contains (g2, rank, cycle length) and the expected
# (number of labeled expansions, ordered pair count, both diameters).
CASES = {
    (4, 4, 4): (16, 4896, 4),
    (4, 4, 5): (10, 4200, 4),
    (4, 4, 6): (1, 552, 5),
    (4, 5, 5): (18, 15660, 4),
    (5, 4, 5): (30, 13860, 4),
    (5, 4, 6): (12, 7200, 5),
    (5, 4, 7): (1, 756, 5),
    (5, 5, 5): (885, 877920, 4),
    (5, 5, 6): (21, 26460, 5),
}


def require(condition, detail):
    if not condition:
        raise AssertionError(detail)


def labels(faces):
    return frozenset().union(*faces)


def incidence(facets):
    result = defaultdict(list)
    for i, face in enumerate(facets):
        for x in face:
            result[face - {x}].append(i)
    return result


def cycle(edges):
    """A connected, 2-regular simple graph is a circle."""
    adj = defaultdict(set)
    for x, y in edges:
        adj[x].add(y)
        adj[y].add(x)
    if not adj or any(len(a) != 2 for a in adj.values()):
        return False
    todo = [next(iter(adj))]
    seen = set(todo)
    while todo:
        for y in adj[todo.pop()]:
            if y not in seen:
                seen.add(y)
                todo.append(y)
    return len(seen) == len(adj)


def sphere(seam, d):
    if d == 4:
        return cycle(seam)
    # In rank five the seam must be a connected closed triangulated
    # surface with Euler characteristic two.
    require(d == 5, d)
    V = labels(seam)
    edges = incidence(seam)
    if len(V) - len(edges) + len(seam) != 2:
        return False
    if not all(cycle(f - {x} for f in seam if x in f) for x in V):
        return False
    seen = {min(V)}
    while True:
        new = seen | labels(e for e in edges if e & seen)
        if new == seen:
            return seen == V
        seen = new


def bfs(facets, adj, source, nr):
    """When nr is true, the second state coordinate records retired labels."""
    todo = deque([(source, frozenset(), 0)])
    seen = {(source, frozenset())}
    dist = {}
    while todo:
        i, retired, length = todo.popleft()
        dist.setdefault(i, length)
        if len(dist) == len(facets):
            return max(dist.values())
        for j in adj[i]:
            if facets[j] & retired:
                continue
            old = retired | (facets[i] - facets[j]) if nr else retired
            if (j, old) not in seen:
                seen.add((j, old))
                todo.append((j, old, length + 1))
    raise AssertionError(('unreachable', source, nr, facets))


def verify(d, m, g):
    C = frozenset(range(m))
    B = frozenset(range(m, m+d-2))
    u, v = m+d-2, m+d-1
    E = [frozenset((i, (i+1) % m)) for i in range(m)]
    L = [e | (B - {j}) for e in E for j in sorted(B)]
    ridges = incidence(L)
    require(all(len(a) == 2 for a in ridges.values()), 'link ridges')
    pairs = [(r, i, j) for r, (i, j) in ridges.items()]
    counts = Counter()
    hist = Counter()
    witness = None
    # Fix the first facet in color zero, excluding the constant coloring.
    for mask in range(2, 1 << len(L), 2):
        counts['all'] += 1
        seam = [r for r, i, j in pairs if ((mask >> i) ^ (mask >> j)) & 1]
        W = labels(seam)
        if len(W) != d+g-2 or not C <= W:
            continue
        counts['support'] += 1
        if not sphere(seam, d):
            continue
        counts['sphere'] += 1
        colors = [(mask >> i) & 1 for i in range(len(L))]
        F = ([e | B for e in E] +
             [f | {(u, v)[b]} for f, b in zip(L, colors)] +
             [r | {u, v} for r in seam])
        require(len(set(F)) == len(F) and all(len(f) == d for f in F), F)
        V = labels(F)
        require(V == frozenset(range(m+d)), V)
        edges = {e for f in F for e in combinations(sorted(f), 2)}
        degrees = Counter(x for e in edges for x in e)
        if min(degrees.values()) < d+2:
            continue
        counts['tested'] += 1
        g2 = len(edges) - d*len(V) + d*(d+1)//2
        require(g2 == g, (d, m, colors, g2))
        adj = [[] for f in F]
        for a in incidence(F).values():
            require(len(a) == 2, (colors, a))
            i, j = a
            adj[i].append(j)
            adj[j].append(i)
        diam, nrdiam = (max(bfs(F, adj, i, nr) for i in range(len(F)))
                        for nr in (False, True))
        require(diam <= nrdiam <= len(V)-d, (d, m, colors))
        hist[diam, nrdiam] += 1
        counts['pairs'] += len(F)*(len(F)-1)
        if (d, m) == (4, 4) and witness is None:
            for a, b in combinations(F, 2):
                if not a & b:
                    # Four exchanges are forced by disjointness.
                    witness = (''.join(map(str, colors)), sorted(a), sorted(b),
                               sorted(sorted(f) for f in F))
                    break
    samples, total, diameter = CASES[g, d, m]
    require((counts['tested'], counts['pairs']) == (samples, total), counts)
    require(hist == {(diameter, diameter): samples}, hist)
    print((d, m), dict(counts), f'g2={g}, (diameter, NR diameter):', dict(hist))
    if (d, m) == (4, 4):
        require(witness is not None, 'missing sharp example')
        gallery = [list(map(int, digits)) for digits in
                   ('0145', '0345', '0346', '2346', '2367')]
        require(all(f in witness[3] for f in gallery), 'missing witness facet')
        require(all(len(set(a) & set(b)) == 3 for a, b in
                    zip(gallery, gallery[1:])), 'invalid step')
        require(set(gallery[0]).isdisjoint(gallery[-1]), 'endpoints')
        print('Witness (colors, endpoints, facets):', witness)
    return counts['tested'], counts['pairs']


if __name__ == '__main__':
    totals = [verify(d, m, g) for g, d, m in CASES]
    print('Total expansions and ordered pairs:', tuple(map(sum, zip(*totals))))
    facets = [frozenset(f) for f in product(*[(2*i, 2*i+1) for i in range(5)])]
    checked = [[] for _ in facets]
    for i, j in incidence(facets).values():
        checked[i].append(j)
        checked[j].append(i)
    edges = {e for f in facets for e in combinations(sorted(f), 2)}
    require(len(edges) - 5*len(labels(facets)) + 15 == 5, 'cross-polytope g2')
    diameters = [max(bfs(facets, checked, i, nr) for i in range(len(facets)))
             for nr in (False, True)]
    require(diameters == [5, 5], 'cross-polytope diameter')
    print('Rank-five cross-polytope:', len(facets)*(len(facets)-1),
          'ordered pairs, diameters', diameters)
