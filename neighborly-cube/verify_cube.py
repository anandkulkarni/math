"""Exact check of four extremal binary polytopes. Run with Python 3.10+.
Optional: python3 verify_cube.py --lean-data  writes CubeData.lean and ExtraData.lean in the current directory.
No third-party modules or floating-point arithmetic are used.
"""
from collections import Counter, deque
from fractions import Fraction
from itertools import combinations
from math import gcd, lcm
from pathlib import Path
import sys

EXAMPLES = [
    (("0011111010","0010100111","0111100011","0000101010"), 5, 1119),
    (("000010011101","111111001000"), 12, 4576),
    (("0000010100111","1111110100100"), 13, 10064),
    (("000101100101001","111101110000110"), 15, 42428),
]

def check(condition, msg):
    if not condition:
        raise ValueError(msg)

def inverse(matrix):
    """Invert by Gauss-Jordan elimination over the rationals."""
    n = len(matrix)
    rows = [list(map(Fraction, row)) + [Fraction(i == j) for j in range(n)]
            for i, row in enumerate(matrix)]
    for j in range(n):
        k = next((i for i in range(j,n) if rows[i][j]), None)
        check(k is not None, "singular facet basis")
        rows[j], rows[k] = rows[k], rows[j]
        pivot = rows[j][j]
        rows[j] = [v/pivot for v in rows[j]]
        for i in range(n):
            if i != j and rows[i][j]:
                rows[i] = [a - rows[i][j]*b for a,b in zip(rows[i], rows[j])]
    return [row[n:] for row in rows]

def verify(seeds, block, expected):
    d = len(seeds[0])
    ids = range(2*d)
    def shift(w,i):
        parts = [w[j:j+block] for j in range(0,d,block)]
        return ''.join(p[i:]+p[:i] for p in parts)
    words = [shift(w,i) for w in seeds for i in range(block)]
    period = block if block == d else 1  # emit every facet for d=10
    check(len(set(words)) == 2*d and all(len(w)==d and set(w)<={'0','1'} for w in words),
          "vertices are not distinct binary words")
    V = [tuple(map(int,w)) for w in words]
    X = [tuple(2*u-1 for u in v) for v in V]
    check(all(tuple(-u for u in x) not in X for x in X), "antipodal pair")
    check(all(sum(col)==0 for col in zip(*X)), "nonzero barycenter")

    def orbit(F):
        return [tuple(sorted((i//block)*block + (i+j)%block for i in F)) for j in range(period)]

    # The coordinate hyperplane x_0 = 1 supports the polytope.
    start = tuple(i for i in ids if V[i][0])
    queue = deque([min(orbit(start))])
    facets = set()
    cert = []
    while queue:
        F = queue.popleft()
        if F in facets:
            continue
        check(len(F)==d, "wrong facet size")
        B = [X[i] for i in F]
        A = inverse(B)
        m = lcm(*(u.denominator for row in A for u in row))
        A = [[int(m*u) for u in row] for row in A]  # A = m B^(-1)
        Y = [[sum(x*u for x,u in zip(X[i],col)) for col in zip(*A)] for i in ids]
        slack = [m-sum(row) for row in Y]
        outside = [i for i in ids if i not in F]
        check(all(slack[i]==0 for i in F) and all(slack[i]>0 for i in outside),
              "not a strict simplex facet")
        # In sign coordinates the normal is A times the all-ones vector.
        h = [sum(row) for row in A]
        eq = [2*u for u in h] + [m+sum(h)]  # convert to a.x <= b for binary x
        g = gcd(*eq)
        eq = [u//g for u in eq]
        for i in ids:
            gap = eq[-1]-sum(a*b for a,b in zip(eq,V[i]))
            check(gap==0 if i in F else gap>0, "bad supporting equation")
        cert.append((sum(1<<i for i in F),eq))
        facets.update(orbit(F))
        # Across ridge F minus j, move the normal along -A[:,j].
        # Stop when the first outside vertex becomes tight.
        for j in range(d):
            options = [(Fraction(slack[i],-Y[i][j]),i) for i in outside if Y[i][j]<0]
            check(bool(options), "missing neighbor")
            t, i = min(options)
            check(sum(s==t for s,_ in options)==1, "nonsimplicial neighbor")
            neighbor = tuple(sorted(F[:j]+F[j+1:]+(i,)))
            if neighbor not in facets:
                queue.append(min(orbit(neighbor)))

    ridges = Counter(R for F in facets for R in combinations(F,d-1))
    pairs = {pair for F in facets for pair in combinations(F,2)}
    check(len(facets)==expected, "unexpected facet count")
    check(set(ridges.values())=={2}, "ridge multiplicity differs from two")
    check(pairs==set(combinations(ids,2)), "missing edge")
    print(f"d={d}  vertices={len(V)}  facets={len(facets)}  certificate_rows={len(cert)}  "
          f"ridges={len(ridges)}  edges={len(pairs)}  antipodal pairs=0")
    return sorted(cert)

if __name__ == "__main__":
    data = {"CubeData.lean": [], "ExtraData.lean": []}
    for seeds,block,count in EXAMPLES:
        d = len(seeds[0])
        cert = verify(seeds,block,count)
        entries = [f"  ({mask}, #{eq})" for mask,eq in cert]
        filename = "CubeData.lean" if block == d else "ExtraData.lean"
        data[filename].append(f"def cert{d} : Array (Nat × Array Int) := #[\n" +
                              ",\n".join(entries) + "\n]\n")
    if sys.argv[1:] == ["--lean-data"]:
        for name,blocks in data.items():
            Path(name).write_text("\n".join(blocks),encoding="utf-8")
