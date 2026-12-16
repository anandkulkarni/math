#!/usr/bin/env python3
"""Illustrations for the earlier small-g2 bounds. Run: python3 check_small.py

Only the Python 3 standard library is needed. The examples come from known
sphere constructions. This is neither a census nor a verification of the proof.
"""

from collections import defaultdict, deque
from itertools import combinations, product


def require(test, detail):
    if not test:
        raise AssertionError(detail)


def boundary(vertices):
    return [frozenset(vertices) - {i} for i in vertices]


def cycle(m, start=0):
    return [frozenset((start + i, start + (i + 1) % m)) for i in range(m)]


def join(left, right):
    return [a | b for a in left for b in right]


def subdivide(facets, size, offset=0):
    """Stellar subdivision at a specified subface of the first facet."""
    face = frozenset(sorted(facets[0])[offset:offset + size])
    new = 1 + max(map(max, facets))
    return [g for f in facets for g in
            ([(f - {i}) | {new} for i in sorted(face)] if face <= f else [f])]


def examples():
    for d in (4, 5, 6):
        simplex = boundary(range(d + 1))
        yield 0, simplex
        yield 0, subdivide(simplex, d)
        for m in range(3, 8):
            base = join(cycle(m), boundary(range(m, m + d - 1)))
            yield 1, base
            yield 2, subdivide(base, d - 1)
            if d >= 5:
                # One cycle label and d-3 simplex labels give a square link.
                yield 3, subdivide(base, d - 2, offset=1)
    cross = [frozenset(f) for f in product(*[(2*i, 2*i+1) for i in range(4)])]
    yield 2, cross
    yield 3, subdivide(cross, 3)
    yield 3, join(cycle(4), cycle(5, 4))


def reachable(facets, adj, source, nr):
    """BFS on facets, recording all previously dropped labels in NR mode."""
    todo = deque([(source, frozenset(), 0)])
    seen = {(source, frozenset())}
    distance = {}
    while todo:
        i, dropped, length = todo.popleft()
        distance.setdefault(i, length)
        if len(distance) == len(facets):
            return max(distance.values())
        for j in adj[i]:
            if dropped & facets[j]:
                continue
            past = dropped | (facets[i] - facets[j]) if nr else dropped
            if (j, past) not in seen:
                seen.add((j, past))
                todo.append((j, past, length + 1))
    raise AssertionError(('unreachable', source, nr, facets))


def check(expected, facets):
    d = len(facets[0])
    require(len(set(facets)) == len(facets) and all(len(f) == d for f in facets), facets)
    n = len(frozenset().union(*facets))
    edges = {e for f in facets for e in combinations(sorted(f), 2)}
    g = len(edges) - d*n + d*(d+1)//2
    require(g == expected, (expected, g, facets))
    ridges = defaultdict(list)
    for i, f in enumerate(facets):
        for x in f:
            ridges[f - {x}].append(i)
    adj = [[] for f in facets]
    for pair in ridges.values():
        require(len(pair) == 2, pair)
        i, j = pair
        adj[i].append(j)
        adj[j].append(i)
    for source in range(len(facets)):
        distance = reachable(facets, adj, source, nr=(g <= 2))
        require(distance <= (n - d) * (1 if g <= 2 else 2), (g, source, facets))
    return len(facets) * (len(facets) - 1)


if __name__ == '__main__':
    totals = defaultdict(list)
    for g, facets in examples():
        totals[g].append(check(g, facets))
    for g, rows in sorted(totals.items()):
        mode = 'nonrevisiting' if g <= 2 else 'ordinary distance <= 2(n-d)'
        print(f'g2={g}: {len(rows)} examples, {sum(rows)} ordered distinct pairs, {mode}')
