"""Check the closing-schedule description and count for 1123, 2113, 2311."""

from itertools import combinations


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


def schedules(n, j=1, prev=0):
    """All nondecreasing lists d with j <= d_j <= n, indexed from 1."""
    if j > n:
        yield ()
        return
    for value in range(max(j, prev), n + 1):
        for rest in schedules(n, j + 1, value):
            yield (value,) + rest


def admissible(d, a):
    n, h = len(d), d[a - 1]
    return (
        h in (a, a + 1, n)
        and all(d[j - 1] in (j, n) or (j == a - 1 and d[j - 1] == a)
                for j in range(1, a))
        and all(d[j - 1] == max(j, h) for j in range(a + 1, n + 1))
    )


def encode(w):
    seen = set()
    p, d = [], []
    for x in w:
        if x in seen:
            check(p[len(d)] == x, ("closing order", w))
            d.append(len(p))
        else:
            seen.add(x)
            p.append(x)
    return tuple(p), tuple(d)


def predicted(n):
    if n < 3:
        return [1, 1, 4][n]
    return (n * n + 11 * n - 20) // 2


def main():
    counts = []
    for n, words in enumerate(avoiding(("1123", "2113", "2311"), 8)):
        actual = {encode(w) for w in words}
        expected = {((), ())} if n == 0 else set()
        for a in range(1, n + 1):
            desc = list(range(n, 1, -1))
            desc.insert(a - 1, 1)
            choices = [d for d in schedules(n) if admissible(d, a)]
            if n >= 3:
                by_position = [3] + [j + 5 for j in range(2, n - 1)] + [n + 2, n]
                check(len(choices) == by_position[a - 1], (n, a, choices))
            expected.update((tuple(desc), d) for d in choices)
        check(actual == expected, (n, next(iter(actual ^ expected), None)))
        check(len(words) == len(actual) == predicted(n), (n, len(words), predicted(n)))
        counts.append(len(words))
    print("1123 2113 2311", counts)


if __name__ == "__main__":
    main()
