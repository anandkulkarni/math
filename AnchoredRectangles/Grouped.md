# A 40.2616% bound by grouping consecutive towers

This supplement to [A 40.204% guarantee for lower-left anchored rectangles](Crowns.md) gives a proposed stronger bound for the same algorithm. It uses the notation and numbered equations there. The idea is to account jointly for the discounted parts of several successive towers, using the same box side throughout. Take

```math
R=137/25,\quad k=1/R,\quad\theta=\gamma=23/25,\quad
b=(R+k)/2,\quad\alpha=1+b,\quad\delta=b\log R-(R-k)/2 .
```

As before, (3) implies the coverage guarantee

```math
\frac{b-1/2+\theta k/2}{1+k+b\log R}>0.402616.
```

For the numerical inequalities below, 1.7011050 < log R < 1.7011060 by summing the first 40 terms of the series in §6 with v = 56/81 and bounding the tail geometrically. In particular δ > b − 1 + 2θk. All terminating decimals used as bounds are rational.

## 1. The box sides

Use the diagonal argument of §3 first on all unsaturated corners off the box sides. It stops each time at a deletion, the hyperbola or a side. Restart after deletions. The possible unsaturated corners remaining are the first and last. For the last, write (M,y) for that corner, (x,Y) for the preceding one, Δ = M − x and H = x + y. Reflect for the first.

With M fixed, maximize the objective over y. The endpoints work as before, including the trivial region r ≤ −(1−k)N. Outside that trivial region, an interior maximum requires

```math
r=M-y\ge (1-k)M+kH,\qquad y\le \frac{k\Delta}{1+k}<\Delta/6 .
```

Indeed, when the first inequality fails strictly, the negative square of the first J term in §3 is inactive. The objective then has second derivative at least 1 − θk/2 on each smooth piece and continuous derivative. Thus it cannot have an interior maximum there.

Write W(S) for the weighted length of the tower section at S. Its slope lies between zero and 2k. The moving right edge has weight 1 − θ almost everywhere along its length, so stationarity gives

```math
W(H)=2\alpha\Delta+(1-\theta)H.
```

If x ≥ y, integrate over the last 2y of height. The tower costs at least y(W(H) − 2ky) ≥ αΔy. Dropping this last corner can only improve the objective.

Otherwise H < 2y and y² ≤ Δ/(6M) ≤ 1/6. Since r is in the right discounted region at the top, the undiscounted part extends at least from the larger of x − Y and −(1−k)N − kH to zero whenever this interval is nonempty. Thus W(H) ≥ (1−k)Y − x. Stationarity, x < y and y ≤ Δ/6 imply Y ≤ 11Δ. Integrating over all H, the gain in the objective from keeping this corner is at most

```math
\alpha\Delta y-\tfrac12 HW(H)+\tfrac12 kH^2
\le -\alpha\Delta x+k/3 .
```

For at least three corners, xY = 1 by the order of operations, hence Δx ≥ 1/11 and the gain is negative. For two corners the first contributes at most α and k/3 < δ. This finishes the reduction.

## 2. Accounting across consecutive towers

For a step from x to X on the hyperbola let c = K − 1. Rearranging (4) and summing shows what is needed. We need the sum of E over all steps, plus the unused integral to either side of the staircase, to cover θ times the total area in (1), where

```math
E=I+(1-1/z)(c-b),\qquad T=2.55R,\qquad G(q)=k(q-R)_+^2/(4q).
```

For the right side of (1), assign an area G(X²) − G(x²) to every step ending at X² ≤ T. For steps ending higher use the actual right area. Apply the same rule to the left side in the reflected staircase, where the step runs from 1/X to 1/x.

To justify this, let Z be the last abscissa of the prefix of steps assigned differences on the right. Those towers have disjoint D intervals and D ≤ Z − 1/Z. Their discounted parts start at D ≥ (1−k)Z + kS. The resulting triangle has area G(Z²). The assigned differences sum to G(Z²) − G(x₁²). If the prefix is nonempty and x₁² > R, the entire integral δ is unused to the left of the first abscissa in log coordinates and pays the missing θG(x₁²) ≤ θG(T) < 0.217. Similarly on reflection, with unused integral to the right. At most one such deficit can arise. Empty prefixes require no payment.

It now suffices to show E covers θ times the two assigned areas on each step. Reflect that step and its assignments if necessary to take w ≥ 1. Use (5) for actual areas. In particular the actual right area is at most

```math
\frac{k(w+1)}2\left(1-\frac{R}{wz}\right)_+ .
```

The case wz ≤ R is unchanged from §4.1. Both assignments vanish.

## 3. Steps containing the full support

Suppose z ≥ Rw. If both sides use actual areas, §4.1 applies verbatim with the new inequality for δ. If both use differences, then z ≤ T and

```math
E\ge\delta-b+1+(b-1)/T>0.46>2\theta G(T).
```

In the mixed case the right side uses actual area and z/w ≤ T. Since z ≥ R and z ≤ Tw,

```math
E\ge\delta-b+1+(1-k)\frac{(w-1)^2}{2w}+\frac{b-1}{Tw}
>\theta k(w+1)/2+0.217.
```

To check the strict inequality, replace δ − b + 1 by 2θk and multiply the difference by w. The leading coefficient exceeds 0.32 and the discriminant is below −0.08.

## 4. Steps outside the support

Let w/z ≥ R. Only the right side matters. If wz ≤ T, substitution of the difference of G values and cancellation (with equality immediate when w = R) reduces the required inequality to

```math
\theta(z+1)(w+R)\le 2R(w-k).
```

Here z ≤ √2.55 and w ≥ R, so the inequality follows at once. If wz > T and z ≥ 2, then w ≥ 2R and E ≥ (c−b)/2 ≥ θk(w+1)/2. The last inequality holds at 2R and the derivative of the left side is larger thereafter.

It remains to treat wz > T and 1 < z < 2. Then w > T/2. Put

```math
a=\frac{w-R}{w+1},\quad v=\frac w{w+1},\quad
Q=\frac{a(w-k)}{\theta(w+1)}.
```

The actual discounted fraction of the tower must be at most Q. By (5) it is bounded above by

```math
\int_0^1(a+h(v-Rt))_+\,dt,\qquad h=z-1.
```

We have a > 0.188, Q ≥ 0.92a and

```math
a-Q=\frac{a(1-\theta)}{\theta(w+1)}
\left(\frac{\theta+k}{1-\theta}-w\right)
\le (1-\theta)h/\theta ,
```

because the ratio in parentheses before subtracting w is below T and w(1+h) > T. If the integrand stays nonnegative before truncation, the integral is a − h(R/2 − v) ≤ Q.

Otherwise the triangle has area at most both (a+h)/2 and (a+h)²/(2Rh). For h ≤ a/2 the first is enough. For a/2 ≤ h ≤ 1 the second bound is convex in h and its endpoint values are

```math
\frac{2.25a}{R},\qquad\frac{(a+1)^2}{2R}.
```

Both are below 0.92a since 0.188 < a < 1 and (a+1)²/a decreases there.

## 5. Steps crossing one endpoint

Assume wz ≥ R, w/z ≤ R and z ≤ Rw. The left assignment vanishes. In the notation of §§4.3 and 5 of the main proof, if wz ≤ T the right assignment is G(wz). Thus it suffices to prove the first bound in (6), the one with the square, since

```math
4wt^2z\theta G(wz)=\gamma Rt^2(a^2-1)^2 .
```

Here s = a − 1 ≤ √2.55 − 1 < 0.6. For wz > T we use actual area, so either bound in (6) suffices as in the main proof.

With the new R, (7) holds by the same argument, now with F₀(R) > 81. Hence (8) holds. Set m = γR/2 = 2.5208.

**For 1 ≤ t ≤ 2 and 0 ≤ s ≤ 1**, use the first bound as in §5. The cubic coefficient is positive and the quadratic coefficient exceeds 6, so the remainder is at least

```math
P-d^2s+6s^2\ge P-d^4/24\ge0.
```

**For 1 ≤ t ≤ 2 and s ≥ 1**, the second bound follows from the last paragraph of §5, since the same strict coefficient inequalities hold with the new constants.

**For 2 ≤ t ≤ R and 0 ≤ s ≤ 0.6**, subtract the first bound divided by 2t from the right side of (8). Use P ≥ d² and P + (2P − d²)s ≥ (3P − d²)s². The result is at least

```math
s^2\left[6t^2-(21+m(2+s)^2)t+18+R^2(1+s)\right].
```

Indeed the constant 18 uses −8/t ≥ −4. The bracket is concave in s. At s = 0 and 0.6 the quadratics in t have positive leading coefficients and discriminants below −130.

**For 2 ≤ t ≤ R and s ≥ 0.6**, subtract the second bound divided by 2t, replacing γ by 1 for a lower bound. The result is at least

```math
1-(3+2R)s+(R^2-3R-5)s^2+(R^2-R)s^3 .
```

Indeed P ≥ 1, the linear coefficient is 3(t−2)² − 1 − 4/t − 2R, and the quadratic coefficient is R² − 3R + (t−3)² − 4 − 2/t. The displayed cubic is positive at 0.6 and increasing thereafter. This finishes the step inequality, the aggregate bound (3), and the proposed guarantee.

Research supplement, December 18, 2026. Developed with ChatGPT and Codex. The estimates use elementary calculus and rational inequalities. This extension has had less independent checking than the main argument. Neither has been formalized in Lean or peer reviewed.

## Appendix. Checking the constants

This JavaScript checks 31 strict inequalities in the estimates. It uses BigInt fractions for comparisons and decimal approximations only to report the results. The arithmetic methods p, s, m, div and e mean addition, subtraction, multiplication, division and exponentiation. The code checks the constants used in the argument. The geometry and the reductions are proved in the text.

See [constants.js](constants.js).
