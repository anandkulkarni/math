"""Exact checks for Three square roots near an integer and exact Euclidean tours.

Run with Python 3.9+ without additional packages. These are finite checks.
The universal arguments are in the accompanying note and Lean source.
"""
from fractions import Fraction as Q
from itertools import permutations, product
from math import isqrt

if not __debug__:
    raise SystemExit("Run without -O so all checks are active.")


def check_pell():
    s, t = 1, 2
    for j in range(1, 501):
        assert t*t == 3*s*s + 1 and s <= t <= 2*s
        a, b, c = 16*s*s-8, 4*s*s+5-4*t, 4*s*s+5+4*t
        assert b == s*s+(t-2)**2 and c == s*s+(t+2)**2
        assert 1 <= min(a, b, c) <= max(a, b, c) <= 17*s*s
        m, w = 8*s, 4*s*s-1
        assert b*c == w*w+8 and m*m*a == 64*(w*w-1)
        X = m*m+a-b-c
        D = X*X-4*m*m*a-4*b*c
        assert D*D-64*m*m*a*b*c == 82944
        if j == 5:
            assert a == 8*199*439
        if j == 23:
            assert (s,t) == (4122901604639,7141075053842)
            assert a == 5590191387562**2+15515245486778**2
        s, t = 2*s+t, 3*s+2*t
    print("Pell identities verified for j = 1 through 500.")


def check_cities():
    points = [(0,0), (7141075053844,4122901604639),
              (14282150107684,8245803209278),
              (19872341495246,23761048696056), (0,23761048696056)]
    K, scale = 76616603028414, 10**100

    def bracket(i, j):
        x, y = points[i]
        u, v = points[j]
        z = ((x-u)**2+(y-v)**2)*scale**2
        q = isqrt(z)
        assert q*q <= z < (q+1)**2
        return q, q+int(q*q < z)

    def length(order):
        edges = [bracket(i, j) for i, j in zip(order, order[1:]+order[:1])]
        return tuple(sum(col) for col in zip(*edges))

    tours = [(0,)+p for p in permutations(range(1,5)) if p[0] < p[-1]]
    assert len(tours) == 12
    low, high = length(tours[0])
    assert tours[0] == tuple(range(5))
    assert (K*scale-high, K*scale-low) == (17361280440,17361280443)
    assert all(length(other)[0] > K*scale for other in tours[1:])
    print("All 12 undirected tours verified. Exactly one has length below K.")
    print("17361280440 < 10^100 (K - OPT) < 17361280443")


def f(z):
    return (z-1/z)/2


def connector(x, y):
    assert 0 <= x and x+1 <= y
    c, u, v = x+y, 1/(2*(x+y)), 4*y
    e = u/(2*v*(v-u))
    tau = c/(c+e)
    q1, q2, q3 = f(tau/u), f(tau/(u-v)), f(-tau/v)
    z1, z2 = q1-x, q3-y
    assert x < z1 < z2 < y and z1+z2 == q2
    for q in (q1,q2,q3):
        d = 1+q*q
        assert isqrt(d.numerator)**2 == d.numerator
        assert isqrt(d.denominator)**2 == d.denominator
    return [z1,z2]


def encode(vectors):
    n = len(vectors)
    M = 1000*(n+1)**2
    scale = Q(1,10*sum(abs(a)+abs(b) for a,b in vectors))
    points = [Q(0)]
    for i,(x,y) in enumerate(vectors,1):
        a,b = sorted((abs(x),abs(y)), reverse=True)
        assert a > 0

        def turn(j):
            d, p, q = M*M+j*j, M*M-j*j, 2*j*M
            return Q(a*p-b*q,d), Q(a*q+b*p,d)

        lo, hi = 0, M
        while hi-lo > 1:
            j = (lo+hi)//2
            dx,dy = turn(j)
            if dy <= 4*i*dx:
                lo = j
            else:
                hi = j
        dx,dy = turn(lo)
        assert dx > 0 and abs(dy/dx-4*i) < Q(1,10)
        left, right = (dy/dx-scale*dx)/2, (dy/dx+scale*dx)/2
        assert (right-left)**2+(right**2-left**2)**2 == scale**2*(x*x+y*y)
        points.extend(connector(points[-1],left))
        points.extend([left,right])
    end = f(Q(4*(n+1)))
    points.extend(connector(points[-1],end))
    points.append(end)
    assert len(points) == 4*n+4
    assert all(x<y for x,y in zip(points,points[1:]))
    return points


def check_parabola():
    for i,j in product(range(25), repeat=2):
        x, h = Q(i,7), 1+Q(j,11)
        connector(x,x+h)
    vectors = [(i,j) for i,j in product(range(-4,5),repeat=2) if i or j]
    for case in [[(1,0)], [(1,1)], vectors, [(10**50,1),(-7,11),(1,10**80)]]:
        encode(case)
    print("Verified 625 rational connector tests and four exact encodings.")


if __name__ == "__main__":
    check_pell()
    check_cities()
    check_parabola()
