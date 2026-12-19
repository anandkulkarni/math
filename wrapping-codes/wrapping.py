"""Uniform wrapping codes at fixed degree multiset. Run directly for exact checks."""
from collections import Counter
from itertools import combinations
from math import factorial, prod
import random


def cuts(word):
    """Return two distinct zero-based cuts, counting positions, not rotations."""
    level = 0
    first = []
    for j, f in enumerate(word):
        if not isinstance(f, int) or f < 1:
            raise ValueError("degrees must be positive integers")
        if level == -len(first):
            first.append(j)
        level += f - 2
    if level != -2:
        raise ValueError("degree sum must equal 2N - 2")
    return first[-1], first[-2]


def sample(degrees, rng=random):
    w = list(degrees)
    rng.shuffle(w)
    j = rng.choice(cuts(w))
    return w[j:] + w[:j]


def valid(w, j):
    slots = w[j]
    for k in range(1, len(w)):
        if slots == 0:
            return False
        slots += w[(j+k) % len(w)] - 2
    return slots == 0


def verify(limit=13):
    words = good = profiles = 0
    for n in range(2, limit+1):
        counts = Counter()
        for bars in combinations(range(2*n-3), n-1):
            p = (-1,) + bars + (2*n-3,)
            w = tuple(b-a for a, b in zip(p, p[1:]))
            actual = {j for j in range(n) if valid(w, j)}
            assert len(actual) == 2 and actual == set(cuts(w)), w
            counts[tuple(sorted(w))] += int(0 in actual)
            words += 1
        for profile, count in counts.items():
            assert count * prod(factorial(v) for v in Counter(profile).values()) == 2*factorial(n-1)
        good += sum(counts.values())
        profiles += len(counts)
    print(words, good, profiles)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O so assertions are enabled")
    verify()
