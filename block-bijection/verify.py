"""Check the block bijection, its coefficients and the separate six-letter count."""

from itertools import combinations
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


FIRST = ("1123", "1322")
SECOND = ("1322", "2113")
OTHER = ("1132", "3112")


def compositions(n):
    if not n:
        yield ()
    for b in range(1, n + 1):
        for rest in compositions(n - b):
            yield (b,) + rest


def schedules(n, opened=(), closed=()):
    """Encode a Dyck path by the two increasing lists of step positions."""
    if len(closed) == n:
        yield opened, closed
        return
    k = len(opened) + len(closed)
    if len(opened) < n:
        yield from schedules(n, opened + (k,), closed)
    if len(closed) < len(opened):
        yield from schedules(n, opened, closed + (k,))


def allowed(sizes, opened, closed):
    start = 0
    for size in sizes:
        end = start + size
        if any(opened[start] < t < opened[end - 1] for t in closed[:start]):
            return False
        start = end
    return True


def orders(sizes):
    hi = sum(sizes)
    first, second = [], []
    for b in sizes:
        first.extend(range(hi - 1, hi - b, -1))
        first.append(hi)
        second.extend(range(hi - b + 1, hi + 1))
        hi -= b
    return first, second


def decode(p, opened, closed):
    w = [None] * (2 * len(p))
    for x, i, j in zip(p, opened, closed):
        w[i] = w[j] = x
    return tuple(w)


def transform(w, source):
    """Recover the cuts at successive remaining maxima and relabel both copies."""
    p = list(dict.fromkeys(w))
    sizes = []
    start = 0
    while start < len(p):
        end = p.index(len(p) - start, start) + 1
        sizes.append(end - start)
        start = end
    pair = orders(sizes)
    check(p == pair[source], ("block order", w, sizes))
    relabel = dict(zip(p, pair[1 - source]))
    return tuple(relabel[x] for x in w)


def coefficients(limit):
    c = [comb(2 * i, i) // (i + 1) for i in range(limit + 1)]
    u, q, f = [1], [0], [1]
    for n in range(1, limit + 1):
        # U = 1 + zU(2U-1), Q = zUC, F(1-2Q) = 1-Q.
        u.append(2 * sum(u[i] * u[n - 1 - i] for i in range(n)) - u[n - 1])
        q.append(sum(u[i] * c[n - 1 - i] for i in range(n)))
        f.append(2 * sum(q[i] * f[n - i] for i in range(1, n + 1)) - q[n])
    return f


def main():
    limit = 7
    predicted = coefficients(limit)
    for n, (left, right) in enumerate(zip(avoiding(FIRST, limit), avoiding(SECOND, limit))):
        paths = list(schedules(n))
        check(len(paths) == comb(2 * n, n) // (n + 1), ("Dyck paths", n))
        images = set()
        for sizes in compositions(n):
            p, q = orders(sizes)
            for opened, closed in paths:
                if allowed(sizes, opened, closed):
                    a = decode(p, opened, closed)
                    b = decode(q, opened, closed)
                    check(a in left and b in right, ("membership", a, b))
                    check(transform(a, 0) == b and transform(b, 1) == a, ("inverse", a, b))
                    images.add((a, b))
        check({a for a, b in images} == left, ("first projection", n))
        check({b for a, b in images} == right, ("second projection", n))
        check(len(images) == len(left) == len(right) == predicted[n],
              ("coefficients", n, len(left), len(right), predicted[n]))
    other = [len(words) for words in avoiding(OTHER, 6)]
    check(other == [1, 1, 4, 18, 85, 413, 2044], ("other", other))
    check(predicted[:6] == other[:6] and predicted[6] == 2047, predicted)
    print("1123 1322 and 1322 2113", predicted)
    print("1132 3112", other)


if __name__ == "__main__":
    main()
