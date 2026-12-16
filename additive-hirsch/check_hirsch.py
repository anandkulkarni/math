#!/usr/bin/env python3
"""Reproduce finite checks for the additive Hirsch bound. Python 3.9+, stdlib.

Each test complex is a sphere by construction. This script tests its graph
and every single facet deletion, including all ordered pairs of distinct
remaining facets. It is neither a census nor a proof for arbitrary spheres.
"""
from collections import defaultdict
from functools import lru_cache
from itertools import combinations, product
from math import comb, isqrt
from typing import NamedTuple

if not __debug__:
    raise RuntimeError("Run without -O so checks are enabled.")


def complex_of(facets):
    return frozenset(map(frozenset, facets))


def boundary(vertices):
    v = frozenset(vertices)
    return complex_of(v - {a} for a in v)


def stacked(d):
    facets = boundary(range(d + 1))
    for i in range(d + 1, 2 * d):
        f = frozenset(range(i - d, i))
        assert f in facets
        facets = (facets - {f}) | complex_of((f - {x}) | {i} for x in f)
    assert frozenset(range(d)) in facets and frozenset(range(d, 2*d)) in facets
    return facets


def cycle(m, offset=0):
    return complex_of((offset + i, offset + (i + 1) % m) for i in range(m))


def join(a, b):
    assert not (vertices(a) & vertices(b))
    return complex_of(f | g for f, g in product(a, b))


def cycle_join(d, m):
    return join(cycle(m), boundary(range(m, m + d - 1)))


def cross(d):
    return complex_of(product(*[(2*i, 2*i + 1) for i in range(d)]))


def cyclic(d, n):
    # Gale evenness for cyclic polytopes of even dimension.
    assert d % 2 == 0
    return complex_of(set().union(*match) for match in combinations(cycle(n), d//2)
                      if len(set().union(*match)) == d)


def vertices(k):
    return set().union(*k)


def edges(k):
    return {tuple(sorted(e)) for f in k for e in combinations(f, 2)}


def rank(k):
    d, = {len(f) for f in k}
    return d


def gtwo(k):
    d = rank(k)
    return len(edges(k)) - d*len(vertices(k)) + comb(d+1, 2)


def macaulay(g):
    a = (1 + isqrt(1 + 8*g)) // 2
    b = g - comb(a, 2)
    assert 0 <= b < a
    return comb(a+1, 3) + comb(b+1, 2)


def link(k, face):
    return complex_of(f - face for f in k if face <= f)


def ridges(k):
    return {f - {x} for f in k for x in f}


def is_prime(k):
    # Every missing d-set must extend some existing ridge.
    all_ridges = ridges(k)
    v = vertices(k)
    for r in all_ridges:
        for x in v - r:
            f = r | {x}
            if f not in k and all(f - {y} in all_ridges for y in f):
                return False
    return True


def key(f):
    return tuple(sorted(f))


def connected_sum(a, b):
    f, g = min(a, key=key), min(b, key=key)
    assert len(f) == len(g)
    rename = dict(zip(key(g), key(f)))
    first = max(vertices(a)) + 1
    rename.update((x, first+i) for i, x in enumerate(sorted(vertices(b) - g)))
    return (a - {f}) | complex_of(map(rename.__getitem__, h) for h in b - {g})


def dual(k):
    incidence = defaultdict(list)
    for i, f in enumerate(sorted(k, key=key)):
        for x in f:
            incidence[f - {x}].append(i)
    graph = [[] for _ in k]
    for i, j in incidence.values():  # also checks exactly two facets per ridge
        graph[i].append(j)
        graph[j].append(i)
    assert all(len(set(row)) == rank(k) for row in graph)
    return graph


def bfs(graph, start, omit=-1):
    assert start != omit
    dist = [-1]*len(graph)
    dist[start] = 0
    queue = [start]
    for v in queue:
        for w in graph[v]:
            if dist[w] < 0 and w != omit:
                dist[w] = dist[v] + 1
                queue.append(w)
    assert len(queue) == len(graph) - (omit != -1), "disconnected after deletion"
    return dist


@lru_cache(maxsize=None)
def all_diameters(k):
    graph = dual(k)
    m = len(graph)
    # -1 denotes no deletion. The last tuple entry is the ordinary diameter.
    return tuple(max(max(bfs(graph, i, omit)) for i in range(m) if i != omit)
                 for omit in list(range(m)) + [-1])


def diameters(k):
    ds = all_diameters(k)
    return ds[-1], max(ds)


class Row(NamedTuple):
    d: int
    n: int
    g: int
    facets: int
    H: int
    D: int
    Dstar: int
    prime: bool
    mass: int
    cap: int


def check(k, expected_g):
    d, v, e = rank(k), vertices(k), edges(k)
    n, g = len(v), gtwo(k)
    assert g == expected_g >= 0
    H = n-d
    D, Ds = diameters(k)
    prime = is_prime(k)
    mass = hsum = lsum = 0
    for x in v:
        lx = link(k, {x})
        nx = vertices(lx)
        induced = {(i, j) for i, j in e if i in nx and j in nx}
        h = gtwo(lx)
        lam = h + len(induced - edges(lx))
        assert 0 <= h <= lam <= g
        if d >= 5 and g > 0 and prime and h == g:
            assert len(nx) == n-1
        mass += lam
        hsum += len(nx) - (d-1)
        lsum += diameters(lx)[1]
    cap = (d-1)*g + 3*macaulay(g)
    assert mass <= cap
    assert hsum == (d+1)*H + 2*g
    if prime and H > 1:
        assert (d+1)*(Ds-H) <= 2*g + 2 + lsum - hsum
    if g == 0:
        assert Ds <= H
    return Row(d, n, g, len(k), H, D, Ds, prime, mass, cap)


def contractions(k):
    # Check the link condition as equality of all faces, not just labels.
    def faces(l):
        return {frozenset(t) for f in l for i in range(len(f)+1)
                for t in combinations(f, i)}

    d = rank(k)
    common = {x: faces(link(k, {x})) for x in vertices(k)}
    seen = set()
    for a, b in sorted(edges(k)):
        s_link = link(k, {a, b})
        s = len(vertices(s_link))
        if s > d+1 or (s, len(s_link)) in seen:
            continue
        if common[a] & common[b] != faces(s_link):
            continue
        seen.add((s, len(s_link)))
        reduced = complex_of((f - {b}) | ({a} if b in f else set())
                             for f in k if not {a, b} <= f)
        assert len(vertices(reduced)) == len(vertices(k))-1
        assert gtwo(reduced) == gtwo(k) - (s-d+1)
        # Check every E not containing both endpoints of the contracted edge.
        # For these E at least one orientation satisfies Lemma 2.1.
        limit = diameters(reduced)[1] + 1
        for omit, facet in enumerate(sorted(k, key=key)):
            if not {a,b} <= facet:
                assert all_diameters(k)[omit] <= limit
        yield s-d+1


def main():
    rows, costs = [], []
    print("case                  d   n   g   facets   H   D   D*  prime  sum_lambda/cap")

    def test(name, k, g, contract=False):
        r = check(k, g)
        rows.append(r)
        print(f"{name:<20} {r.d:2} {r.n:3} {r.g:3} {r.facets:6} {r.H:4} {r.D:3}"
              f" {r.Dstar:4} {str(r.prime):>6}  {r.mass}/{r.cap}")
        if contract:
            costs.extend(contractions(k))
        return r

    for d in range(4, 11):
        test(f"simplex({d})", boundary(range(d+1)), 0)
        r = test(f"stacked({d})", stacked(d), 0, d <= 6)
        assert r.Dstar == r.D == r.H
    for d in (4, 5, 7):
        for m in (5, 9, 13):
            test(f"cycle_join({d},{m})", cycle_join(d,m), 1, m == 5)
    for d in range(4, 8):
        r = test(f"cross({d})", cross(d), comb(d,2)-d, d <= 5)
        assert r.D == r.Dstar == d
    for d, n in [(4, 8), (4, 10), (6, 9)]:
        k = cyclic(d,n)
        r = test(f"cyclic({d},{n})", k, comb(n-d, 2), True)
        assert r.mass == r.cap
        if (d,n) == (4,10):
            labels = sorted(k, key=key)
            i, j, omit = (labels.index(frozenset(map(int, t)))
                          for t in ("0129", "3456", "0123"))
            assert (r.D,r.Dstar) == (5,6)
            assert bfs(dual(k), i)[j] == 4
            assert bfs(dual(k), i, omit)[j] == 6
    for m, t in [(4, 5), (5, 6), (6, 7)]:
        test(f"cycles({m},{t})", join(cycle(m), cycle(t,m)), (m-3)*(t-3)+1, True)

    for d in (4, 5):
        a, b = cross(d), cycle_join(d, 5)
        row = test(f"sum({d})", connected_sum(a,b), gtwo(a)+gtwo(b))
        ha, hb = len(vertices(a))-d, len(vertices(b))-d
        assert not row.prime and row.H == ha+hb
        assert row.Dstar <= max(ha, diameters(a)[1])+max(hb, diameters(b)[1])

    assert set(costs) == {0, 1, 2}
    print("Top-level examples:", len(rows))
    print("Prime nonsimplex averaging tests:", sum(r.prime and r.H > 1 for r in rows))
    print("Top-level individual deletions:", sum(r.facets for r in rows))
    print("Top-level ordered distinct pairs, counting each deletion and no deletion:",
          sum(r.facets*(r.facets-1)**2 for r in rows))
    print("Selected admissible contractions by g2 decrease:",
          {c: costs.count(c) for c in sorted(set(costs))})
    print("Examples with D* > D:", sum(r.Dstar > r.D for r in rows))
    print("All checks passed.")


if __name__ == "__main__":
    main()
