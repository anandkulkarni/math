#!/usr/bin/env python3
"""Certificates for OEIS A401600. Run with python3 verify_A401600.py (Python 3.9+).

No dependencies, floating point, inverse trigonometry or tolerance tests.
An entry +/-k is an arc of zero-based circle k, counterclockwise/clockwise.
The face is on the left. None of these particular certificates uses circle 0.
"""
from functools import lru_cache
from math import factorial, isqrt

CASES = {
    224: [(176, 142), (178, 144), (223, 81)],
    315: [(-314, 134, 96, 101, 176, 245, -304, -153, -77, -70, -201)],
    349: [(-348, -304, -153, -77, -70, -201, -314, 134, 96, 101, 176, 245)],
    1176: [(848, 329), (955, 632), (1174, 787), (1175, 788)],
}

# Endpoints are integers in units of 1/S. Round every operation outwards.
S = 10**48


def check(ok, why):
    if not ok:
        raise ArithmeticError(why)


class Interval:
    __slots__ = ("lo", "hi")

    def __init__(self, lo, hi):
        self.lo, self.hi = lo, hi

    def __add__(self, b):
        return Interval(self.lo + b.lo, self.hi + b.hi)

    def __sub__(self, b):
        return Interval(self.lo - b.hi, self.hi - b.lo)

    def __mul__(self, b):
        if isinstance(b, int):
            a, c = self.lo * b, self.hi * b
            return Interval(min(a, c), max(a, c))
        ends = (self.lo*b.lo, self.lo*b.hi, self.hi*b.lo, self.hi*b.hi)
        return Interval(min(ends)//S, -((-max(ends))//S))

    def __truediv__(self, b):
        check(b.lo > 0, "divisor not certified positive")
        inv = Interval(S*S//b.hi, -((-S*S)//b.lo))
        return self * inv

    def sqrt(self):
        check(self.lo >= 0, "square root not certified real")
        return Interval(isqrt(self.lo*S), isqrt(self.hi*S)+1)


def integer(k):
    return Interval(k*S, k*S)


def trig(parity):
    # Taylor polynomial for cos(1) or sin(1), with alternating remainder.
    den = factorial(60)
    num = sum((-1)**(m//2) * (den//factorial(m))
              for m in range(parity, 61, 2))
    # The omitted tail is at most 1/61!, hence less than 1/S.
    return Interval(num*S//den-1, -((-num*S)//den)+1)


COS, SIN = trig(0), trig(1)


@lru_cache(None)
def unit(k):
    # Complex exponentiation by squaring encloses exp(i*k).
    if k == 0:
        return integer(1), integer(0)
    if k == 1:
        return COS, SIN
    x, y = unit(k//2)
    u, v = x*x-y*y, x*y*2
    if k % 2:
        return u*COS-v*SIN, u*SIN+v*COS
    return u, v


@lru_cache(None)
def center(k):
    x, y = unit(k)
    return x*k, y*k


@lru_cache(None)
def radius2(k):
    return integer(1) + (integer(1)-COS)*(2*k*(k+1))


def sub(p, q):
    return p[0]-q[0], p[1]-q[1]


def det(p, q):
    return p[0]*q[1] - p[1]*q[0]


def crossings(i, j):
    """Map sign of det(q-p_i, q-p_j) to the enclosed crossing q."""
    a, b = center(i)
    x, y = sub(center(j), (a, b))
    d = x*x+y*y
    l = d + radius2(i) - radius2(j)
    h = d*radius2(i)*4 - l*l
    if h.hi < 0:
        return {}
    check(h.lo > 0, ("inconclusive intersection", i, j))
    w = h.sqrt()
    return {s: (a+(l*x-w*y*s)/(d*2), b+(l*y+w*x*s)/(d*2))
            for s in (-1, 1)}


def sign(k):
    return 1 if k > 0 else -1


def verify(n, cycle):
    # A positive arc puts the entire left face inside a disk, so it is finite.
    check(any(k > 0 for k in cycle), "no positive arc")
    check(len(cycle) >= 2 and len(set(map(abs, cycle))) == len(cycle),
          "need distinct circle indices")
    check(all(0 < abs(k) < n for k in cycle), "index out of range")
    tests = 0
    for t, cur in enumerate(cycle):
        prev, nxt = cycle[t-1], cycle[(t+1) % len(cycle)]
        i, s = abs(cur), sign(cur)
        # Incoming crossing with prev, then outgoing crossing with nxt.
        # In each turn the determinant of the directed tangents must be positive.
        start = (abs(prev), -s*sign(prev))
        end = (abs(nxt), s*sign(nxt))
        pts = {(j, side): p for j in range(n) if j != i
               for side, p in crossings(i, j).items()}
        check(start in pts and end in pts and start != end, ("endpoints", i))
        a, b = pts.pop(start), pts.pop(end)
        chord = sub(b, a)
        # On the same circle an open CCW arc A->B lies on the right
        # of oriented chord AB. All other crossings must lie on the left.
        # Reverse that test for CW. Each inequality holds on the full interval.
        for label, q in pts.items():
            margin = det(chord, sub(q, a))*s
            check(margin.lo > 0, ("arc obstructed or inconclusive", i, label))
            tests += 1
    return tests


if __name__ == "__main__":
    for n, cycles in CASES.items():
        # For each multi-face claim the cycles even use disjoint circle sets.
        ids = [abs(k) for cycle in cycles for k in cycle]
        check(len(ids) == len(set(ids)), "overlapping certificates")
        total = sum(verify(n, cycle) for cycle in cycles)
        print(f"n={n}: certified face sizes {[len(c) for c in cycles]} "
              f"({total} strict chord tests)")
