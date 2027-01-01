"""Check both extreme-letter decompositions as sets of words and as OGFs."""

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


B = ("1231", "1213", "2132", "2231")
D = ("1312", "2132", "2213", "3231")


def paired(labels, forbidden):
    for p in permutations(labels):
        if not any(forbidden(a, b, c) for a, b, c in combinations(p, 3)):
            yield tuple(x for y in p for x in (y, y))


def build_b(n, smaller):
    for i in range(n):
        for left in paired(range(1, i + 1), lambda a, b, c: c < a < b):
            # The optional crossing on the left is by its largest letter.
            for extra in range(min(2, n - i)):
                cut = i + extra
                middle = (n,) if extra == 0 else (cut, n, cut)
                for w in smaller[n - 1 - cut]:
                    right = tuple(x + cut for x in w)
                    yield left + middle + (n,) + right
                    if right:
                        yield left + middle + right[:1] + (n,) + right[1:]


def build_d(n, smaller):
    for i in range(n):
        for left in paired(range(n - i + 1, n + 1), lambda a, b, c: b < a < c):
            for w in smaller[n - 1 - i]:
                yield left + (1, 1) + tuple(x + 1 for x in w)
            if n - i >= 2:
                for w in smaller[n - 2 - i]:
                    yield left + (1, 2, 1, 2) + tuple(x + 2 for x in w)
            if n - i == 2:
                yield left + (2, 1, 2, 1)


def coefficients(limit):
    # K = z(1+z)C. Multiply B and D by their respective denominators.
    c = [comb(2 * i, i) // (i + 1) for i in range(limit + 1)]
    k = [0] + [c[i - 1] + (c[i - 2] if i >= 2 else 0) for i in range(1, limit + 1)]
    b, d = [1], [1]
    for n in range(1, limit + 1):
        b.append(2 * sum(k[i] * b[n - i] for i in range(1, n + 1)) - k[n])
        d.append(sum(k[i] * d[n - i] for i in range(1, n + 1))
                 + (c[n - 2] if n >= 2 else 0))
    return b, d


def main():
    limit = 7
    b, d = coefficients(limit)
    for patterns, construct, predicted in ((B, build_b, b), (D, build_d, d)):
        smaller = []
        for n, words in enumerate(avoiding(patterns, limit)):
            candidates = list(construct(n, smaller)) if n else [()]
            built = set(candidates)
            check(len(built) == len(candidates), ("ambiguous decomposition", patterns, n))
            check(words == built, (patterns, n, next(iter(words ^ built), None)))
            check(len(words) == predicted[n], (patterns, n, len(words), predicted[n]))
            if patterns == B:
                if n == 3:
                    check((3, 1, 3, 2, 1, 2) in words, "straddling example")
                for w in words:
                    for j, letter in enumerate(w):
                        if letter == n:
                            for x in range(1, n):
                                if x in w[:j] and x in w[j+1:]:
                                    check(w.index(x) == j - 1, ("straddling", w, j, x))
            smaller.append(words)
        print(" ".join(patterns), [len(words) for words in smaller])


if __name__ == "__main__":
    main()
