# A half-area bound through 31 lower-left anchors

**Proposed finite theorem.** For at most 31 distinct points of the unit square including the origin, the maximum area of an empty-interior packing of axis-parallel rectangles with those lower-left corners is at least $0.50003974$. The argument is computer-assisted.

This extends the calculations in *TwentyNine.md* and *Thirty.md*. We use their record reduction, clipping, endpoint movement, logarithmic rounding and multiplier argument, with the changes below. We use the sharp guarantees through 14 from those notes and *SharpThirteen.md* and *SharpFourteen.md*, and the guarantees $f_{29}=0.50077378$ and $f_{30}=0.50015872$ from *Thirty.cpp*. The calculation recomputes all fractions through 28 on the same grid as in that program. No unproved sharp value above 14 is assumed.

As before, first take the nonorigin points in general position in the open square and finally pass to a limit. A single internal record means one point other than the anchor is both leftmost and lowest. Multiple means there are at least two internal records. All counts include the corresponding anchor.

## 1. Notation and scales

Write $M$ for the optimal area, $A$ for the largest empty origin area, and $(x_i,h_i)$ for the $m$ records after the origin in increasing order of abscissa. Set $x_{m+1}=h_0=1$. The two partitions of the staircase have respective areas and counts

$$
V_i=(x_{i+1}-x_i)(1-h_i),\qquad W_i=(1-x_i)(h_{i-1}-h_i),\qquad j_i,\ k_i.
$$

Both sums of counts equal $N=n-1$. The intersection area is $O_i=(x_{i+1}-x_i)(h_{i-1}-h_i)$. Add twice $A$ to the sum of the two packings and divide by two. The first and last pairs are nested. After exchanging axes if necessary, the smaller box is a left strip of the larger, with respective areas $V=\rho W,W$.

For the inner calculation use $H=74$, $\delta=\log(1+1/H)$, $\epsilon=1/(8H^2)$, $r=7/16$ and the tiny-area cutoff $1/20000$. The clipped estimate $B$ includes the origin and satisfies $M\ge B+rD$ where $D$ is the area removed from the staircase by clipping at $A$. We use the old profiles

$$
B+cA\ge P_n(c),\qquad M-d(c)A\ge L_n(c),\qquad
d(c)=c+\frac{c^2}{2(r-c)}
$$

for $c=0,0.01,\ldots,0.13$. The first inequality is for multiple records. Also compute $L_n^{\rm mult}(c)$ by excluding the single case in the second. The code rounds $d(c)$ upwards. The inner calculation uses only the old coupling of *TwentyNine.md*, with larger counts now through 28. We use $f_j$ for the ordinary guarantees, rounded down unless exact arithmetic is specified.

In either calculation the terminal grid index $t$ is a random rounding of $T/\delta$ where $T=-\log A$. Every log coordinate uses the same random shift. In true units write $x[t],z[t]$ for lower and upper enclosures of $\exp(-t\delta)$, as in *Thirty.cpp*. If $t>0$, necessarily $x[t+1]\le A\le z[t-1]$. For each realization allow a multiplier $\lambda\ge5\epsilon$ and let $e$ be $\lambda-5\epsilon$ rounded down to the scale of the calculation. One unused count pays at least $e$ even after allowing for zero edges. Thus nullcost in the program represents $2e$ in doubled-area units.

For a multiple-record box whose clipped estimate uses the old forms, the inner calculation gives $B\ge\mathbb E b_\omega$. Here $b_\omega$ may be the lower bound from the rounded path of that realization, with error and multiplier charges included. This statement holds in expectation. It allows an improvement to $b_\omega$ by tracking the first edge. The packing and choice of forms defining $B$ are fixed before rounding.

## 2. A stronger nested estimate

Use the new estimate for $4\le j\le10$ and $12\le k\le28$ where $j,k$ count the smaller and larger boxes. Write $M_S,M_W$ for optimal fractions in their own coordinates, $a,A$ for their respective origin fractions, and $B,D$ for the clipped estimate and loss in the larger box. We seek a minimum of affine functions of $\rho$ bounding $\rho M_S+M_W$ from below.

### 2.1. Both multiple

If $a>0.70$, use $0.70\rho+f_k$. Otherwise the integral estimate of *TwentyNine.md* applies for any grid value $c$ between zero and $0.13$ because $a\le1-c/r$. Consequently

$$
\rho M_S+rD\ge \rho L_j^{\rm mult}(c)+cA.
$$

We may also use negative $c$ down to $-0.13$ by replacing $L_j^{\rm mult}(c)$ on the right by $P_j(-c)$. Indeed $A\ge\rho a$ and $M_S\ge P_j(-c)+ca$. For each rounded realization choose one such $c$, then add the lower bound $b_\omega$ for that realization. Taking expectations is valid since the displayed inequality holds for each choice with the same left side. The minimum of all these affine functions is a common lower bound.

### 2.2. Smaller single, larger multiple

Write the distinguished point as $(u,z)$ in the smaller box and $(\rho u,z)$ in the larger. This is the first record of the larger box. If $z>0.70$ the ordinary alternative of Section 2.1 suffices. Otherwise

$$
rD\ge c(A-\rho u),\qquad
M_S\ge\max(u,z)+f_{j-1}(1-u)(1-z)
$$

for every $c\le r(1-z)$, including negative values. This follows from the northeast quadrant of that point and $A\ge\rho u$. For an interval of possible $z$ choose $c$ in steps of $0.01$ between $-0.25$ and $0.25$ satisfying the inequality throughout. With $b=f_{j-1}$ a valid small coefficient is

$$
\min\left\{b,\ \min_z\big[z+b(1-z)^2-cz\big]\right\}.
$$

Indeed on $u\ge z$ the expression bounding $M_S-cu$ has nonnegative slope because $1-b\ge1/4$. On $u\le z$ the other possible endpoint $u=0$ gives at least $b$. Use large coefficient $b_\omega+cA$ as above.

The following refinement gives possible intervals and bounds for $b_\omega$. All $j-1$ nonanchor points of the small box lie in the first vertical strip of the larger box. Its second record lies to their right. Thus the first vertical count $i$ is at least $j-1$ and its horizontal partner $l$ satisfies $l\ge i$.

* If the first vertical coefficient is lost in a merge or a zero edge, at least $j-1$ vertical and one horizontal units are lost. The usual reduced path allows two units for that lost pair. Hence one can add $(j-2)e/2$ to its undoubled lower bound. Further merges and zero edges pay for their own omitted pairs.
* If that coefficient survives, the original first pair survives intact. Only the final vertical coefficient in a merged group can survive. Its clipped first height is $\max(z,A)$. If its rounded log index is $q$ with $1\le q<t$, use $x[q+1]\le z\le z[q-1]$. For $q=t$ allow $0\le z\le z[q-1]$. At the chosen multiplier, minimize the first edge over $i\ge j-1,\ l\ge i$. Add the unrestricted remainder, which by reflection is precisely the prefix dynamic-program value at $t-q$ for the same terminal index $t$. This prefix includes the origin and count offset. Add the ordinary $2e$ charge when $q=t$ since at least one other original edge disappeared. Also use the unrestricted lower bound when it is stronger.

The routine record implements this split. It can skip the refinement by using the unrestricted lower bound and $0\le z\le0.70$. In the tiny-area case the ordinary clipped estimate of *TwentyNine.md* supplies $b_\omega$ directly. For $t<\lfloor H/3\rfloor=24$, even allowing for all corrections, $x[t]-(2+5N)\epsilon>0.71>f_{k-2}+0.04$. Thus the origin alone suffices for the coarse table entries. In all cases $cA$ is evaluated at the cheaper endpoint of its enclosing interval. The preselected ratio used in choosing $c$ affects strength only.

### 2.3. Larger single

Both boxes have the same distinguished point. Their northeast child boxes are nested with counts $j-1,k-1$. Suppose their combined optimum is bounded below by a minimum of forms with child coefficients $b,e'$ for the smaller and larger child, where $1/2\le b\le1$ and $1/2<e'\le1$. The two-breakpoint argument of *TwentyNine.md* gives a lower bound from each form

$$
Q(\rho;b,e')=\min_{0\le z\le1}
\left\{\rho[z+b(1-z)^2]+z+e'(1-z)^2+
(1-\rho)(1-b)z(1-z)\right\}.
$$

Take the least over child forms. This works directly for the chosen coefficients because $e'\ge 1-b$. Numerically we relax the final minimization to $z\ge0$.

If the larger child is multiple, use the two forms of the old nested estimate with the selected parameter for $j-1,k-1$. If it is single, put $b_0=f_{j-2}, e_0=f_{k-2}$ and $y=0.19$ for $j=4$, $0.32$ otherwise. Let $\sigma$ be the ratio of child areas. For $\sigma\le y$ use child coefficients $b_0,e_0$. Indeed the derivative at zero of the quadratic for $Q(\sigma;b_0,e_0)$ is nonnegative at $y$ as checked by the code, and is nonincreasing in $\sigma$. Thus its minimum is at zero. For $\sigma\ge y$ the ordinary child guarantees give coefficients $1/2$ and $f_{k-1}+(f_{j-1}-1/2)y$. The minimum of these alternatives applies without knowing $\sigma$.

### 2.4. From samples to linear forms

The three case bounds can be combined by a minimum of affine functions of $\rho$. This includes the individual functions before minimization over $z$ in $Q$. The resulting concave function is a valid lower bound. At each sample ratio in RHO, the program evaluates a lower enclosure by taking the least of the estimates and the $0.70\rho+f_k$ alternative. For each consecutive pair of samples take the chord of the lower enclosures. On its own interval it lies below the concave bound. Therefore the minimum over all extended chords is valid everywhere on $[0,1]$. Rounding the slope and intercept as in build is safe because the line passes at or below the left sample and has no larger slope. The program checks that the resulting coefficients $\alpha,\beta$ satisfy

$$
7/16\le\alpha\le0.70,\qquad f_k\le\beta\le0.70 .
$$

Write $L_{j,k}(V,W)$ for the resulting homogeneous minimum of forms $\alpha V+\beta W$. The coefficients are fixed before any coordinate changes in the outer calculation.

## 3. Crossing estimates at size 31

The outer grid uses $H=108$. Use the special estimates of Sections 3 and 4 only when $173\delta\le T\le280\delta$, decided before moving coordinates. In this interval $A\le0.21$. The two transition indices are also checked with the plain estimates used outside. Use the stronger nested estimates throughout. The tiny-area cutoff is unchanged.

Activate a crossing estimate when both counts $j,k$ belong to $[4,14]$. In the formulas of this section use the exact $f_j=(j+1)/(2j)$, $C_j=j/(2(j-1))$, $g_j=C_j-f_j$ and $D_j(s)=s/j+s^2/(4C_j)$. For a single box, if either normalized coordinate of the distinguished point is $x$, the covered fraction is at least $f_j+C_j(x-1/j)^2$. As in *Thirty.md* normalize the overlap to the unit square and let $V$ be the tall area, $W$ the wide area, $O$ their overlap in the original scale.

**Both multiple.** Use $\max(P_j(0),f_j)V+\max(P_k(0),f_k)W$.

**Both single with empty overlap apart from the anchor.** Use the separated bound of *Thirty.md* with $d=0.079$,

$$
(f_j-D_j(d))V+(f_k-D_k(d))W+2dO.
$$

**Both single with a shared distinguished point.** Put $c=C_j,\ e'=C_k,\ G=g_j+g_k$. Use

$$
cV+e'W+G\min\{0,(3V-7O)/4,(3W-7O)/4\}.
$$

To prove this, divide by $O$ and put $a=V/O-1,\ b=W/O-1,\ t=\min(a,b)$. Write the shared point as $(u,z)$. The excess over $cV+e'W$ in these units is bounded below by

$$
\max(u,z-au)+a(1-c)u+\max(z,u-bz)+b(1-e')z-(c+e')(u+z-uz).
$$

When $t\ge1$, taking the two maxima at least $u,z$ gives a nonnegative result since $2c+e',c+2e'\le2$. For $t\le1$ suppose $u\le z$. Bound the first maximum by $cu+(1-c)(z-au)$ and the second by $z$. The resulting affine function of $u$ has its minimum at $0$ or $z$. At zero it is nonnegative. At $z$ it is at least

$$
(c+e')z^2-\left(2(c+e'-1)-t(1-e')\right)z
\ \ge\ -G(1-t/2)^2\ \ge\ -G(1-3t/4).
$$

Here $1-e'\ge c+e'-1$ and $(c+e'-1)^2/(c+e')\le G$ by minimizing the two diagonal quadratics separately. The other ordering is symmetric.

**Tall multiple, wide single.** Put $U=0.81,\ h=r(1-U),\ c=0.04$ and $\eta=h-c$. If the overlap contains no other point, or the distinguished point has overlap abscissa $u>U$, use

$$
\max(P_j(0),f_j)V+(f_k-D_k(d))W+UdO .
$$

Otherwise the distinguished point $(u,z)$ in overlap coordinates has $u\le U$. In the tall box the normalized largest origin fraction $A_V$ is at least $uO/V$, because there is no point to its left within the overlap. Also its normalized clipping loss satisfies $rD_V\ge h(A_V-zO/V)$. Therefore the tall box contributes at least

$$
P_j(c)V+(h-c)uO-hzO.
$$

In the wide box write $x=uO/W$. At fixed $x$ the usual single-box expression $W[\max(x,z)+C_k(1-x)(1-z)]-hzO$ is minimized at $z=x$ because $h\le1-C_k$. Hence the two boxes together give at least

$$
P_j(c)V+Wf_k+W\left[C_k(x-1/k)^2+(\eta-hO/W)x\right].
$$

Minimize the bracket over all real $x$, then use $O^2/W\le O$. The resulting form is

$$
P_j(c)V+\left(f_k+\eta/k-\eta^2/(4C_k)\right)W
-\left(h/k-(h^2-2hc)/(4C_k)\right)O .
$$

The reflected case interchanges counts and orientations. In all other count ranges use the ordinary estimate.

These forms satisfy the same clipping and rounding conditions as in *Thirty.md*. In particular for $\alpha V+\beta W+\gamma O$, the coefficients $\alpha,\beta$ are in $[1/2,1]$, $|\gamma|\le0.158$, $\alpha+\beta+2\gamma\ge0$, $\alpha+\beta+\gamma\le2$ and $4\gamma_+\le2-\alpha-\beta$. In the separated form $4\gamma=0.632$ and both other coefficients are at most $5/8$. In the mixed positive-overlap form $4\gamma<0.256$ and the single coefficient is at most $5/8$. Negative overlap terms use an upper enclosure of $O$. In evaluating the shared estimate the factor multiplying $G$ is rounded down and $g_j,g_k$ are rounded up. For the mixed negative-overlap form use a lower enclosure of the positive gain and an upper enclosure of the overlap penalty.

## 4. Collapsing a pair of records at a boundary

The ordinary end fallback after a merge can be improved when exactly two count units are lost. We do this before moving coordinates. At the left end apply the following operation whenever

$$
j_1=1,\qquad \min(k_1,k_2)=1,\qquad 4\le j=j_2\le10,\qquad
12\le K=\max(k_1,k_2)\le28 .
$$

This cannot apply with only two records, since $j_2=29$ in that case. Use the reflected test at the right. When $m=3$ the two tests cannot both pass. Indeed they would force $j_1=k_3=1$ and $j_2,k_2$ between 4 and 10, so both $k_1=j_3=1$ and $j_2=k_2=28$, a contradiction. For $m\ge4$ the operations use disjoint groups.

Keep the vertical packing. In the horizontal packing an alternative partition of the first two horizontal boxes uses the first vertical box and $W'=[x_2,1]\times[h_2,1]$. The latter has $K=k_1+k_2-1$ anchors. It is nested with the second vertical box. Take weight $\tau=0.35$ on this alternative with the stronger nested estimate and $1-\tau$ on the original ordinary partition. This is a convex combination of guarantees on that region. The other records keep their own estimates. In particular both end operations can be combined by taking the corresponding mixtures on the disjoint regions.

Clip all coordinates below $A$ to $A$, which only lowers the positive costs in this group. Use the clipped coordinates below. Set $w=x_2-A,\ b=1-h_1,\ s=h_1-h_2$, and use a selected form $\alpha,\beta$ of the nested estimate. Write

$$
a=(1-\tau)f_j+\tau\alpha,\qquad
B=(1-\tau)f_K+\tau\beta.
$$

The contribution before division by two is at least

$$
(1+\tau)wb+a(x_3-x_2)(b+s)
+(1-\tau)[f_{k_1}(1-A)b+f_{k_2}(1-x_2)s]
+\tau\beta(1-x_2)(b+s).
$$

We claim this is at least the cost of a collapsed record at $(A,h_2)$ with coefficients $a,B$ and counts $j,K$, namely $[a(x_3-A)+B(1-A)](b+s)$. The product constraint gives $b\ge w/x_2$ and $s\le A(1-x_2)/x_2$.

* If $k_1=1$, the difference equals $(1+\tau-a-\tau\beta)wb+(1-\tau)(1-f_K)(1-A)b-(a+B)ws$. It is nonnegative by $ws\le A(1-A)b$ and $(1-\tau)(1-f_K)\ge A(a+B)$.
* If $k_2=1$, the difference is $(1+\tau-a-\tau\beta)wb+[(1-\tau)(1-f_K)(1-x_2)-(a+B)w]s$. If the bracket is negative use both product bounds and complete the square in $1-x_2$. It suffices that $1+\tau-a-\tau\beta\ge A(a+B)^2/[4(1-\tau)(1-f_K)]$.

Both numerical inequalities hold for $a,B,\beta\le0.70,\ f_K\le13/24,\ A\le0.21$. Reflection proves the right-end case. The collapse preserves the remaining product constraints and frees exactly two count units. Its large coefficient is at least ordinary. If the pair survives, the program can use

$$
(1-\tau)(f_jV+f_KW)+\tau L_{j,K}(V,W)+2e .
$$

The code rounds the gain down regardless of sign.

## 5. Reduction and charges in the outer calculation

Use the record moves and merging rule of *Thirty.md*. The last vertical coefficient of a group survives. If its horizontal partner wins the minimization, retain their entire form. Otherwise keep the winning earlier horizontal coefficient and the last vertical coefficient separately. The small coefficient at a nested end cannot survive alone. A separately retained coefficient of a crossing pair of count $j$ is at least $f_j-D_j(d)$ as checked for the profile terms. A discount can occur only if a partner of count at least four was lost.

After logarithmic rounding each omitted count pays $e$ as in Section 1. The dynamic program includes the following possibilities in the special interval.

* An intact original end uses its nested estimate. An intact interior pair uses its crossing estimate, with an additional $2e$ if now at a boundary. An ordinary pair outside the active crossing range now at a boundary is covered by the ordinary fallbacks below.
* An ordinary interior pair from a merge can pay $2e$. With one separately discounted coefficient the lost partner pays $4e$, and the other omitted entry in that merge pays at least $e$ more. With two discounted coefficients the two distinct lost partners pay $8e$ in total.
* For an ordinary fallback at a boundary one may charge $3e$ whenever at least three units were lost. Outside the counts of Section 4 the code also allows the ordinary cost with only $2e$. Inside those counts it allows the weighted nested cost of Section 4 with $2e$. To see why this suffices, if only two units were lost at the left boundary, the original first vertical count must be 1. Either the first pair vanished, the second pair survived an abscissa merge, or the second vertical and first horizontal coefficients survived separately. Thus one of the two original horizontal counts is 1. In the indicated count range Section 4 already performed the collapse. At the right boundary, retaining both coefficients from the original final pair leaves its nested estimate intact. Otherwise the same unit-count test follows with the roles exchanged. A subsequent loss in a collapsed group supplies further units independently.
* If only one positive edge remains, take the ordinary or nested cost, whichever is smaller, with at least $2e$ for the lost pair. This also covers a surviving weighted estimate since it is a convex combination. A surviving intact crossing pair needs both lost ends and pays $4e$. A discounted coefficient can occur on this sole edge only when $m\ge3$. Of the $2(m-1)$ lost count entries, one is at least four per discount. This supplies the extra $2e$ even after charging $5e$ for a single discount or $8e$ for two. The code may further decrease this cost by the nonpositive difference between a cheaper nested cost and the ordinary cost.

In the plain interval use the ordinary reduction and charges from *TwentyNine.md* with the stronger nested estimates. Both versions use the rounding subtraction $\epsilon(X+Y+8AR)$ from *Thirty.md*, with $X=\exp(q-T)$, $Y=\exp(-p)$, $R=\exp(p-q)$ for consecutive rounded log coordinates $p,q$. All computations use integer enclosures on the $10^{-8}$ scale with wider intermediate products where needed. The multiplier heuristic can stop at any tried value. A lower bound at that value is sufficient.

## 6. Verification

Compile with assertions enabled using a C++17 compiler supporting signed 128-bit intermediate integers.

~~~sh
clang++ -O3 -std=c++17 ThirtyOne.cpp -o verify
./verify
~~~

The two additional plain estimates at indices 173 and 280 are $0.50066251$ and $0.50032522$. At size 31 the single-record estimate is $0.50015866$ and the multiple-record estimate is $0.50003974$. The latter is the smaller guarantee. The calculation is finite and makes no assertion for all larger sizes.

