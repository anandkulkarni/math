#!/usr/bin/env python3
"""Exact checks for extremal maximal matchings. Python 3.10+, standard library."""
import re
from fractions import Fraction
from collections import defaultdict
from itertools import product
from pathlib import Path

if not __debug__:
    raise RuntimeError("Run without -O so that checks are active.")

ABC = "ABC"
STATES = ("MM", "MU", "UM", "EE", "ME", "EM", "EU", "UE")
POS = dict(A=3, B=2, C=4)
BENT = "AABAABAABAABAA"


def dot(v, w):
    assert len(v) == len(w)
    return sum(a*b for a, b in zip(v, w))


def step(v, m):
    return tuple(dot(v, col) for col in zip(*m))


def run(v, matrices, word):
    for x in word:
        v = step(v, matrices[x])
    return v


def count(system, word):
    v, matrices, f = system
    return dot(run(v, matrices, word), f)


def words(n):
    return map("".join, product(ABC, repeat=n))


def mirror(v):
    return tuple(v[STATES.index(s[::-1])] for s in STATES)


def local(k, a, b="", j=None):
    """Count possible internal edge sets in a single ring given the two ports."""
    ports = [0, 1] + ([j+1, j] if b else [])
    edges = [i for i in range(6) if k == "P" or i not in (0, j)]
    result = 0
    for bits in product((0, 1), repeat=len(edges)):
        occ = [0]*6
        for p, state in zip(ports, a+b):
            occ[p] = int(state == "E")
        for i, chosen in zip(edges, bits):
            occ[i] += chosen
            occ[(i+1) % 6] += chosen
        if max(occ) > 1 or any(occ[i]+occ[i-1] == 0 for i in range(6)):
            continue
        if all(bool(occ[p]) == (state != "U") for p, state in zip(ports, a+b)):
            result += 1
    return result


def allowed(k, a, b):
    if k == "P":
        return all(x+y in ("MM", "UM", "MU", "EE") for x, y in zip(a, b))
    return (a == b == "EE" or
            all(x+y in ("ME", "EM", "UU") for x, y in zip(a, b)))


def derive(k):
    K = [[int(allowed(k, a, b)) for b in STATES] for a in STATES]
    f = tuple(local(k, a) for a in STATES)
    matrices = {x: [step([local(k, a, b, j) for b in STATES], K) for a in STATES]
                for x, j in POS.items()}
    return step(f, K), matrices, f


# Independent transcription of Theorems 3.2 and 4.2 in Chen and Zhang.
def published(k):
    if k == "P":
        v, f = "32241111", "53322222"
        data = (
            "32241111 21120101 21121010 21110000 11021011 10120111 11021010 10120101",
            "32241111 21031021 21120101 11021011 10210100 21110000 10110100 11021010",
            "32241111 21121010 20130112 10120111 21110000 12011000 10120101 11011000"
        )
    else:
        v, f = "111200111", "533222221"
        data = (
            "111200111 010210100 001201010 000200111 101000000 110000000 001101000 010110000 100000000",
            "111200111 101101000 010210100 101000000 010100010 000200111 010100000 001101000 000100010",
            "111200111 001201010 110110000 110000000 000200111 001100100 010110000 001100000 000100100"
        )
    matrices = {x: [tuple(map(int, row)) for row in rows.split()]
                for x, rows in zip(ABC, data)}
    return tuple(map(int, v)), matrices, tuple(map(int, f))


def compare_all_words(system, paper):
    """Check linear equivalence over the rationals. Close the initial row's
    span under joint block-diagonal transitions. The terminal difference
    must vanish throughout this invariant space, hence for all words.
    """
    v, matrices, f = system
    w, other, g = paper
    final = f + tuple(-x for x in g)
    basis, queue = {}, [v+w]
    while queue:
        row = tuple(map(Fraction, queue.pop()))
        for col, pivot in basis.items():
            if row[col]:
                row = tuple(x-row[col]*y for x, y in zip(row, pivot))
        if not any(row):
            continue
        col = next(i for i, x in enumerate(row) if x)
        row = tuple(x/row[col] for x in row)
        assert dot(row, final) == 0
        basis[col] = row
        for x in ABC:
            queue.append(step(row[:8], matrices[x])+step(row[8:], other[x]))
    return len(basis)


def check_lean(k, system):
    """Read the coefficients of the Lean step and compare with local enumeration."""
    v, matrices, f = system
    src = Path(__file__).with_name("Chains.lean").read_text(encoding="utf8")
    def coeff(expr):
        terms = [t.strip() for t in expr.split("+")]
        assert all(t in ["r."+x for x in "abcdefgh"] for t in terms)
        return tuple(terms.count("r."+x) for x in "abcdefgh")
    prefix = "| "+k+" => "
    start = src.split("def start :", 1)[1].split(prefix+"⟨", 1)[1].split("⟩", 1)[0]
    assert v == tuple(map(int, start.split(",")))
    assert f == coeff(src.split("def closeRow ", 1)[1].split(prefix, 1)[1].splitlines()[0])
    for x in ABC:
        body = src.split("| "+k+", "+x+" =>", 1)[1].split("⟨", 1)[1].split("⟩", 1)[0]
        assert list(zip(*(coeff(e) for e in body.split(",")))) == matrices[x]
    assert "".join(re.findall("[ABC]", src.split("def bent : List Letter := ")[1].splitlines()[0])) == BENT


def graph(k, word):
    """Build the graph directly, with the outgoing pair reversed at each cut."""
    pair = (0, 1)
    nxt = 2
    edges = {}
    for turn in "A"+word+"A":
        ring = [*pair, *range(nxt, nxt+4)]
        nxt += 4
        for i in range(6):
            edges[tuple(sorted((ring[i-1], ring[i])))] = None
        j = POS[turn]
        pair = (ring[j+1], ring[j])
        if k == "P" and nxt < 6*(len(word)+2):
            edges[pair[0], nxt] = edges[pair[1], nxt+1] = None
            pair = (nxt, nxt+1)
            nxt += 2
    h = len(word)+2
    assert (nxt, len(edges)) == ((6*h, 8*h-2) if k == "P" else (4*h+2, 5*h+1))
    return list(edges)


def by_edges(k, word):
    """Edge sweep, no ring states. Every vertex guesses unmatched or must match
    at its first edge. Cover every must-match vertex once, forbidding U-U edges."""
    edges = graph(k, word)
    last = {u: i for i, edge in enumerate(edges) for u in edge}
    seen = set()
    dp = {(0, 0): 1}  # bit masks of unmatched and still-to-be-matched vertices
    for i, edge in enumerate(edges):
        for u in edge:
            if u not in seen:
                seen.add(u)
                bit = 1 << u
                dp = {t: n for (a, b), n in dp.items()
                      for t in ((a | bit, b), (a, b | bit))}
        mask = sum(1 << u for u in edge)
        forget = sum(1 << u for u in edge if last[u] == i)
        out = defaultdict(int)
        for (a, b), n in dp.items():
            if a & mask == mask:
                continue
            if not b & forget:
                out[a & ~forget, b] += n
            if b & mask == mask:
                out[a & ~forget, b ^ mask] += n
        dp = out
    assert set(dp) == {(0, 0)}
    return dp[0, 0]


def certificates(k, system):
    v, matrices, f = system
    def after(word, start=v):
        return run(start, matrices, word)
    def check(d, budget):
        if min(d) > 0:
            return 1, 0, min(d), dot(d, f)
        assert budget and dot(d, f) > 0
        children = [check(step(d, m), budget-1) for m in matrices.values()]
        return (1+sum(z[0] for z in children), 1+max(z[1] for z in children),
                min(z[2] for z in children), min(dot(d, f), *(z[3] for z in children)))
    def compare(r, s, depth):
        return check(tuple(a-b for a, b in zip(r, s)), depth)
    I = [tuple(int(i == j) for j in range(8)) for i in range(8)]
    assert mirror(v) == v and mirror(f) == f
    for x, y in zip(ABC, "ACB"):
        for u in I:
            assert after(x, mirror(u)) == mirror(after(y, u))
        assert all(min(row) >= 0 and max(row) > 0 for row in matrices[x])
        assert min(step((1,)*8, matrices[x])) > 0
    first = [after("B"*i) for i in range(6)]
    long = [after("B"*6, u) for u in I]
    tests = [[compare(after("A", r), after("B", r), 7) for r in first+long],
             [compare(after("C", r), mirror(after("B", r)), 4) for r in first[2:]+long],
             [compare(after("BC"+x), after("BBB" if x != "C" else "CCC"), 4)
              for x in ABC]]
    for name, group in zip(("A", "C", "BCx"), tests):
        print(k, name, "nodes, depth, min leaf entry, min closing margin:",
              sum(z[0] for z in group), max(z[1] for z in group),
              min(z[2] for z in group), min(z[3] for z in group))
    assert count(system, "BC")-count(system, "BB") == (1 if k == "P" else 0)
    if k == "P":
        d = tuple(x-y for x, y in zip(after(BENT), after("A"*14)))
        for n in range(4):
            print("straight extension", n, "gap", dot(d, f), "row", d)
            assert dot(d, f) > 0
            if n == 3:
                assert min(d) > 0
            d = step(d, matrices["A"])


def threshold(system):
    """All words of lengths 2..14, split in half to reuse partial products."""
    v, matrices, f = system
    tr = {x: list(zip(*m)) for x, m in matrices.items()}
    for n in range(2, 15):
        mid = n//2
        suffix = [(b, run(f, tr, b[::-1])) for b in words(n-mid)]
        best, winners = -1, []
        for a in words(mid):
            p, q, r, s, t, u, y, z = run(v, matrices, a)
            for b, (i, j, k, l, d, e, g, h) in suffix:
                score = p*i+q*j+r*k+s*l+t*d+u*e+y*g+z*h
                if score > best:
                    best, winners = score, [a+b]
                elif score == best:
                    winners.append(a+b)
        print("h", n+2, "max", best, "winners", winners)
        if n < 14:
            assert winners == ["A"*n]
        else:
            assert set(winners) == {BENT, BENT.replace("B", "C")}


if __name__ == "__main__":
    for k in "PH":
        system, paper = derive(k), published(k)
        check_lean(k, system)
        rank = compare_all_words(system, paper)
        assert rank == (8 if k == "P" else 9)
        print(k, "published recurrence equivalent, joint reachable dimension", rank)
        certificates(k, system)
        for n in range(6):
            for word in words(n):
                assert count(system, word) == count(paper, word)
                if n <= 3:
                    assert count(system, word) == by_edges(k, word)
        for word in [BENT, "A"*14, "B"*14, "CABCCABBCB", "CBABACCBCB", "BBBCCC", "BBBBCC"]:
            c = by_edges(k, word)
            print(k, word, c)
            assert c == count(system, word) == count(paper, word)
        if k == "P":
            assert count(system, BENT) == 434700017131123
            assert count(system, "A"*14) == 434690779328099
            threshold(system)
    print("All checks passed.")
