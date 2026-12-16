#!/usr/bin/env python3
"""Check the polynomial identities and regenerate 100 vertex counts for A401498.

Python 3.9+, standard library only. For the geometric and transcendence
arguments see A401498.pdf. No transcendental calls or floating-point tests.
"""
from itertools import product
from math import factorial
from pathlib import Path


def check(condition, detail):
    if not condition:
        raise ArithmeticError(detail)


def identities():
    # The entries of 2G(0) are 2-(a-b)^2. For 3 circles both sides
    # have degree at most 6 in each variable, for 2 at most 4.
    # Agreement on the full grid proves equality by polynomial interpolation.
    for a, b, c in product(range(7), repeat=3):
        x, y, z = 2-(a-b)**2, 2-(b-c)**2, 2-(c-a)**2
        det = 8 + 2*x*y*z - 2*(x*x+y*y+z*z)
        check(det == -2*((b-a)*(c-a)*(c-b))**2, (a, b, c))
        # Here a,b are radii and c the distance.
        check(4*a*a*b*b - (a*a+b*b-c*c)**2 ==
              ((a+b)**2-c*c)*(c*c-(a-b)**2), (a, b, c))
    # At step pi and index gap 2 the radii differ by 4. With d=2,
    # the determinant multiplied by four is -12*((4*a+6)^2-4).


# All intervals use integer endpoints in units of 1/S. Leibniz bounds
# enclose cos(1). Chebyshev iteration advances to all cos(k) needed.
S = 10**100


def multiply(x, y):
    ends = [u*v for u in x for v in y]
    return min(ends)//S, -((-max(ends))//S)


def sub(x, y):
    return x[0]-y[1], x[1]-y[0]


def scale(k, x):
    check(k >= 0, k)
    return k*x[0], k*x[1]


def terms(n):
    f = factorial(88)
    num = sum((-1)**j * (f//factorial(2*j)) for j in range(45))
    check(factorial(90) > S, "Taylor tail too large")
    cosine = [(S, S), (num*S//f-1, -((-num*S)//f)+1)]
    for _ in range(2, n):
        cosine.append(sub(scale(2, multiply(cosine[1], cosine[-1])), cosine[-2]))

    def distance2(a, b):
        return sub(scale(a*a+b*b, (S, S)), scale(2*a*b, cosine[abs(a-b)]))

    radii2 = [distance2(k, k+1) for k in range(n)]
    count = 0
    for b in range(n):
        for a in range(b):
            x, y = radii2[a], radii2[b]
            t = sub(sub(distance2(a, b), x), y)
            h = sub(scale(4, multiply(x, y)), multiply(t, t))
            check(h[0] > 0 or h[1] < 0, ("unresolved sign", a, b))
            if h[0] > 0:
                count += 2
        yield b+1, count


if __name__ == "__main__":
    identities()
    data = list(terms(100))
    check([v for _, v in data[:16]] == [n*(n-1) for n in range(1, 16)] + [238],
          "initial terms")
    expected = "".join(f"{n} {v}\n" for n, v in data)
    check(Path(__file__).with_name("b401498.txt").read_text() == expected,
          "data mismatch")
    print("Verified both polynomial identities and 100 terms of A401498.")
