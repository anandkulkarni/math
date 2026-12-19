# Lower-left anchored rectangle packing through 29 points

**Theorem.** In the unit square, let a set of n points include the origin. Use one axis-parallel rectangle per point, with the point at its lower left, disjoint interiors, and no point inside any rectangle. For $n\le29$ one can cover at least $0.50037174$ of the square. For $n\le12$ the sharp guarantee is $(n+1)/(2n)$.

This is a computer-assisted proof. The finite calculation in *TwentyNine.cpp* is part of it. It addresses the half-area question of Freedman and the sharp version in [Bian, Conjecture 2](https://arxiv.org/abs/1809.01769). It makes no priority claim.

We allow zero area. Work first with nonorigin points having distinct coordinates in the open square. Perturbation and compactness of the list of upper-right corners extend the conclusion to boundaries and ties. A point strictly inside a limiting rectangle, or an overlap of interiors, would persist under sufficiently small perturbations. All fraction bounds transfer to rectangular boxes by separate positive rescaling of each axis.

## 1. Geometry and the induction statements

Write M for the optimum area, and A for the area of a largest empty origin rectangle. The nonorigin points, scanned by increasing abscissa, have successive record lows $(x_i,h_i)$ for $1\le i\le m$. Put $h_0=x_{m+1}=1$. The height available for each width is limited by the lowest point strictly to its left, so $A=\max_{0\le i\le m} x_{i+1}h_i$.

Consider two packings. The first uses vertical boxes $[x_i,x_{i+1}]\times[h_i,1]$ and the second uses horizontal boxes $[x_i,1]\times[h_i,h_{i-1}]$. Points on cut edges are assigned to the box on the right or above. Each family accounts for all $N=n-1$ nonorigin points with positive counts $j_i,k_i$, respectively. Each box has its own origin, the record point. Both packings include a largest origin rectangle. It overlaps no box interior since that would place the box anchor in its interior. Thus M is at least A plus half the sum of optimal areas in all these boxes.

Write $f_n$ for a guaranteed fraction. In addition to the ordinary estimate using $f_{j_i}$ and $f_{k_i}$ in the boxes, we will use coupled estimates for the first and last pairs of boxes when $m\ge2$. Each coupled estimate is a minimum of linear forms in the areas, with each coefficient in $[r,1]$ where $r=7/16$.

**Clipping.** To discount box areas, increase every $x_i,h_i$ below A to A. Both families' boxes shrink, $x_1=h_m=A$ now, and $x_{i+1}h_i\le A$ still. For either estimate let B denote the resulting lower bound, including A. In the calculation we may use the larger of the ordinary and coupled clipped estimates, also denoted by B. The two families each cover the same union of northeast quadrants. Clipping removes exactly the part of this union outside $[A,1]^2$. If its removed area is D, the coefficient bounds give
$$ M\ge B+rD.$$
This statement uses the original, uncut point counts. Only the area credits change. In particular, if $Y(s)$ is the lowest height of any nonorigin point strictly to the left of s, with default value 1, then
$$D\ge\int_0^A(1-Y(s))\,ds.$$

For $c\in\{0,0.01,\ldots,0.13\}$ use
$$d=c+\frac{c^2}{2(r-c)},\qquad \theta=1-c/r.$$
Round d up and $\theta$ down on the $10^{-8}$ grid. The auxiliary guarantees are
$$ B+cA\ge P_n(c)\quad(m\ge2),\qquad M-dA\ge L_n(c)\quad(\mathrm{all}\,m).$$
P is needed for all c through 26 points and only for $c=0$ thereafter. L is needed through 12 points. These guarantees are proved simultaneously, using only strictly smaller boxes from earlier sizes. In particular the statement about P is for the clipped estimate itself.

For $m=1$ use $A+f_{n-1}(1-A)^2$. More generally the lower bound for $M+pA$ is the minimum of $(1+p)A+f_{n-1}(1-A)^2$ over $[0,1]$, for $p=0,-d$. For $m\ge2$ both P and L follow from the same calculation below, with the appropriate linear adjustment to A.

## 2. The coupled estimate for a pair

The first two boxes, one of each orientation, share an anchor and height. In coordinates of the larger box, the smaller is the left strip of width $\rho=V/W$, where V and W are their areas, with counts $j\le k$. The last pair has this structure on exchanging axes. Use ordinary estimates except when a coupling parameter has been selected for the counts, with $2\le j\le12$, $j\le k\le26$. The chosen c depends only on counts. It must satisfy $P_k(c)\ge f_k$ and $L_j(c),\theta\ge r$. The source also checks upper bounds of 1.

**If the larger box has at least two internal records**, denote its origin area fraction by A and that of the smaller box by a. For $0<s\le\rho$, $Y(s)\le\min(1,\rho a/s)$ by emptiness of the rectangles with dimensions $s,Y(s)$ in the smaller box. For $s>\rho$, $Y(s)\le a$. If $a\le\theta$, these inequalities give
$$rD\ge cA-d\rho a.$$
Indeed the integral of $r(1-b/s)_+$ from zero to A, with $b=\rho a$, is convex in A. Its tangent of slope c at $A=b/(1-c/r)$ has intercept $rb\log(1-c/r)\ge-db$ by the logarithm series. The tangent point is at most $\rho$, and beyond $\rho$ the actual integrand is still at least c. This also holds at $c=0$.

Consequently the larger box covers fraction at least $P_k(c)-d\rho a$, and the smaller covers at least $L_j(c)+da$. If $a>\theta$ use the smaller origin rectangle and the ordinary larger guarantee. A bound for the sum of the two covered areas in this case is therefore
$$\min\{VL_j(c)+WP_k(c),\ V\theta+Wf_k\}.$$

**If the larger box has a single internal record**, the smaller has that same sole record, since it contains at least one point other than its anchor. Write its coordinates in the two boxes as $(u,z)$ and $(\rho u,z)$. With $b=f_{j-1}$ and $e=f_{k-1}$, the two fractions are bounded below by
$$\max(u,z)+b(1-u)(1-z),\qquad \max(\rho u,z)+e(1-\rho u)(1-z).$$
At fixed z the area-weighted sum is piecewise linear in u and bounded below by the lesser value at $u=z$ and $u=z/\rho$, even if the latter exceeds 1. The excess over separate minima is respectively $(W-V)e z(1-z)$ or $(W-V)z[1-b(1-z)]$. Both are at least $(W-V)(1-b)z(1-z)$. Thus use
$$\min_{0\le z\le1}\{V[z+b(1-z)^2]+W[z+e(1-z)^2]+(W-V)(1-b)z(1-z)\}.$$
For fixed z the small coefficient is $b-bz+z^2\ge b-b^2/4\ge r$. The large coefficient is at least $f_k$, by the one-strip minimum, and at most $z+(1-z)[e(1-z)+(1-b)z]\le1$. The small coefficient is also at most 1. In these comparisons we may use the exact sharp child constants whenever proved, then round b and e downward for numerical evaluation. For the subtracted coefficient b in the excess term, the code instead uses the upper ceiling of the sharp value. This makes that term a lower bound too. The code relaxes the final quadratic minimization to $z\ge0$, which only lowers the evaluated bound.

Take the minimum of both cases. In particular the large coefficient is always at least the ordinary one. This matters when boxes merge.

## 3. Reduction to a saturated frontier

When $A\le1/500$ use the ordinary bound. In the clipped coordinates the vertical total area is at least
$$1-A-A\sum_{i=1}^m (1-x_i/x_{i+1})\ge1-(m+1)A.$$
The same holds horizontally by reflection. Each count is at most $n-m$, so the lower bound for $B+pA$ is
$$ f_{n-m}-\max(0,(m+1)f_{n-m}-1-p)/500.$$
The program uses $p=0$ for every nonnegative adjustment here.

For larger A use the coupled bound. Fix a minimizing linear form at each end. At fixed A the cost is affine in each internal abscissa $x_i$ on $[x_{i-1},\min(x_{i+1},A/h_{i-1})]$. Move to a minimizing endpoint. A coincidence with the next record or the preceding record allows a merge. Otherwise the product constraint is tight, including the possibility of reaching 1 since the preceding height is at least A. In a merge keep the lower height, the rightmost vertical coefficient (all previous widths vanished) and the smallest horizontal coefficient (the horizontal widths are equal). This only decreases cost. Continue with the fixed retained coefficients, moving only abscissae. After finitely many merges and endpoint moves all remaining products satisfy $x_{i+1}h_i=A$.

Each merged group retains one vertical and one horizontal count from that group. All omitted counts were positive, so a group of size g omits at least $2(g-1)$ units of combined budget. The following possibilities exhaust the reduced costs.

* Interior groups retain ordinary coefficients.
* A merged first group that does not reach the last record retains an ordinary vertical coefficient. Its retained horizontal coefficient is ordinary or at least ordinary for its retained count, since the first horizontal box was large.
* A merged last group retains the last vertical coefficient. If it keeps the last horizontal coefficient, the coupled form survives. Otherwise both coefficients are at least ordinary for their counts. This also applies if the whole list merges.
* An unmerged end retains the coupled form or the ordinary form specified by its counts.

Thus an end using the ordinary estimate when a coupling was prescribed can be charged at least one omitted pair of counts. If there is only one surviving edge, it has either the ordinary estimate or a coupled form, and at least one pair was omitted. The same rules hold when a zero-width edge is later removed by rounding. No unproved geometric assumption about the existence of a configuration with the new counts is needed.

## 4. Finite verification

Set $T=-\log A$, $t_i=\log(x_{i+1}/A)$. These increase from zero to T. For consecutive values p,q put $X=e^{q-T}$, $Y=e^{-p}$ and $R=e^{p-q}$. On the saturated frontier the vertical and horizontal areas are $(X-A)(1-R)$ and $(Y-A)(1-R)$, respectively.

Use $H=50$, $\delta=\log(1+1/H)$ and $\epsilon=1/(8H^2)$. Round every log coordinate t, including T, to $\delta\lfloor t/\delta+U\rfloor$ with the same uniform U on $[0,1)$. This preserves order and expectations, and a rounded difference has range length at most $\delta$. For a variable Z of range length b,
$$0\le E e^Z-e^{EZ}\le(b^2/8) E e^Z.$$
To see this, the second derivative of $\log E e^{sZ}$ is the variance under exponential weighting, at most $b^2/4$ by comparison with squared distance to the range midpoint. Integrate twice and use $1-e^{-x}\le x$.

For twice the area guarantee subtract $2\epsilon A$ from the rounded origin credit $2A$ and subtract $\epsilon(X+Y+8AR)$ per edge. Indeed the positive terms of the two areas are X, Y and twice AR. The rounded logarithm of AR has range length at most $2\delta$. Negative terms can only help by Jensen's inequality. Fixed coefficients are between 0 and 1, and subsequently minimizing over them at the rounded values only lowers the bound. For an additional term $cA$ in the undoubled guarantee use $cA(1-\epsilon)$, and for $-dA$ simply use $-dA$. The continuous guarantee dominates the expectation of these corrected values.

At each rounded terminal index independently, add $\lambda(\sum_i(j_i+k_i)-2N)$ to the doubled guarantee, with $\lambda\ge5\epsilon$, and relax the count totals. Each omitted pair of counts or zero edge can pay $2(\lambda-5\epsilon)\ge0$, even including its rounding correction. For a positive first or last edge use the lesser of the coupled cost and the ordinary cost plus this charge. For a single edge add one charge to the lesser of the two costs. The areas then coincide, so either end can be treated as the small one. At all edges minimize over counts from 1 to $N-1$. The shortest path over increasing grid indices gives a lower bound. Any multiplier tried is valid. The choice of trial values affects only the strength of the calculation.

*TwentyNine.cpp* uses integer scale $10^8$ and bounds the powers $e^{-l\delta}$ by repeated multiplication by $50/51$ with outward rounding. The grid reaches the cutoff when the upper enclosure falls to $1/500$. Area proxies are rounded down and subtracted corrections up. The dynamic program keeps twice the cost in squared scale and uses 128-bit intermediate products in the quadratic. The lower convex hull of counts versus fractions suffices for interior edges. At a fixed right endpoint, both area proxies increase when scanning predecessors backwards, so the minimizing count on the hull moves only forward. Boundary costs use direct enumeration. The elementary origin bound minus the maximum rounding error can skip terminal indices meeting all targets. The code asserts that this covers terminal index zero.

The procedure stores positive and negative adjustments from the same shortest path. To select c for later use it scores valid choices at a fixed proxy ratio depending only on the two counts. The ratio is a heuristic for selecting among proved linear forms and is never assumed to be the actual ratio.

## 5. Conclusion and reproduction

The induction starts with $f_1=1$. The one-strip induction sends $f_{n-1}=n/[2(n-1)]$ to $(n+1)/(2n)$. For $3\le n\le12$ the program checks the multi-strip guarantee against the ceiling of that sharp target before storing its floor. Equally spaced diagonal points $(i/n,i/n)$ show sharpness. The next point forces width or height at most $1/n$ at every nonfinal anchor. Summing individual area maxima gives the claimed fraction, attained by vertical strips.

Thereafter the program takes the lesser of the one-strip and multi-strip bounds. Output columns give n, the guarantee in units of $10^{-8}$, the two component bounds and the chosen percentages for smaller counts beginning at two. At n=2 the multi-strip case is absent. The last row at 30 falls below half and does not supply a counterexample.

Compile and run with assertions enabled.

```sh
clang++ -std=c++17 -O3 TwentyNine.cpp -o verify29
./verify29 > reproduced29.txt
diff -u TwentyNine.txt reproduced29.txt
```

This calculation is not Lean verified and does not establish priority.
