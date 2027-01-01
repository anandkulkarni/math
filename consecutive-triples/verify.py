"""Check the transfer for every subset containing 1231 and 3213."""

from itertools import combinations, permutations
from math import comb


def check(ok, context):
    if not ok:
        raise AssertionError(context)


def instances(patterns, limit):
    """Expand rank patterns to all matching quadruples over [limit]."""
    return {
        tuple(triple[int(rank) - 1] for rank in pattern)
        for triple in combinations(range(1, limit + 1), 3)
        for pattern in patterns
    }


def avoiding(patterns, limit):
    """Generate all avoiders by inserting both copies of the new maximum.

    Deleting this pair preserves avoidance and nonnesting. Gaps i and j
    count old letters to the left of each new occurrence. Every pair
    opened before i must close before j, and all other pairs close later.
    """
    forbidden = instances(patterns, limit)
    words = {()}
    yield words
    for n in range(1, limit + 1):
        new = set()
        for w in words:
            pairs = [(w.index(x), len(w) - 1 - w[::-1].index(x)) for x in range(1, n)]
            for i in range(len(w) + 1):
                lo = max([i] + [b + 1 for a, b in pairs if a < i])
                hi = min([len(w)] + [b for a, b in pairs if a >= i])
                for j in range(lo, hi + 1):
                    v = w[:i] + (n,) + w[i:j] + (n,) + w[j:]
                    if not any(t in forbidden for t in combinations(v, 4)):
                        new.add(v)
        words = new
        yield words


BASE = ("1231", "3213")
EXTRAS = ("1321", "2132", "2312", "3123")
MASKS = range(1 << len(EXTRAS))
BITS = {p: 1 << i for i, p in enumerate(EXTRAS + BASE)}


def triple_mask(p):
    """Record which xyzx correspond to consecutive triples yxz in p."""
    mask = 0
    for y, x, z in zip(p, p[1:], p[2:]):
        ordered = sorted((x, y, z))
        pattern = "".join(str(1 + ordered.index(i)) for i in (x, y, z, x))
        mask |= BITS[pattern]
    return mask


def components(w):
    """Cut at every return to zero and recover each component's labels."""
    queue, p = [], []
    for x in w:
        if x not in queue:
            queue.append(x)
            p.append(x)
            check(len(queue) <= 2, ("height", w))
        else:
            check(queue.pop(0) == x, ("closing order", w))
            if not queue:
                yield tuple(p)
                p = []
    check(not queue, ("unfinished", w))


def expand(p):
    yield p[0]
    for x, y in zip(p, p[1:]):
        yield y
        yield x
    yield p[-1]


def first_two(limit):
    """Recurrence for the base pair, using ranks numbered from 0."""
    b = [0, 1]
    previous = {(0, 1): 1, (1, 0): 1}
    b.append(sum(previous.values()))
    for m in range(3, limit + 1):
        previous = {
            (i, j): sum(previous[j - (j > i), k - (k > i)] for k in range(m)
                        if k != j and (i - j) * (i - k) > 0)
            for i in range(m) for j in range(m) if i != j
        }
        b.append(sum(previous.values()))
    return b


def main():
    limit = 6
    extra_instances = {v: BITS[p] for p in EXTRAS for v in instances((p,), limit)}
    b = {s: [0] for s in MASKS}
    counts = {s: [1] for s in MASKS}
    for n, words in enumerate(avoiding(BASE, limit)):
        if n == 0:
            check(words == {()}, words)
            continue
        direct = [0] * len(MASKS)
        for w in words:
            seen = 0
            for t in combinations(w, 4):
                seen |= extra_instances.get(t, 0)
            parts = list(components(w))
            check(tuple(x for p in parts for x in expand(p)) == w, ("inverse", w))
            inferred = 0
            for p in parts:
                inferred |= triple_mask(p)
            check(seen == inferred, ("transfer", w, seen, inferred))
            direct[seen] += 1
        perms = [triple_mask(p) for p in permutations(range(n))]
        for s in MASKS:
            banned = BITS[BASE[0]] | BITS[BASE[1]] | s
            b[s].append(sum((seen & banned) == 0 for seen in perms))
            # Choose the label set of the first nonempty component.
            predicted = sum(comb(n, m) * b[s][m] * counts[s][n - m] for m in range(1, n + 1))
            actual = sum(direct[t] for t in MASKS if not (s & t))
            check(actual == predicted, ("EGF", n, s, actual, predicted))
            counts[s].append(actual)
    check(b[0] == first_two(limit), ("first-two recurrence", b[0]))
    added = BITS["3123"]
    check(b[added] == [0, 1] + [1 + 2 ** (m - 2) for m in range(2, limit + 1)], b[added])
    check(counts[0][6] == 16448 and counts[added][3] == 21, "small values")
    print("All 16 admissible pattern sets checked through n =", limit)
    print("1231 3213", counts[0], "components", b[0][1:])
    print("1231 3213 3123", counts[added], "components", b[added][1:])


if __name__ == "__main__":
    main()
