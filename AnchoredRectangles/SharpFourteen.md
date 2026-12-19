# Sharp anchored packing for fourteen points

**Theorem.** Every set of fourteen points in the unit square, including the origin, permits a packing of interior-disjoint empty axis-aligned rectangles with the specified lower-left anchors covering at least $15/28$. Only the evenly spaced diagonal minimizes the optimum.

This is a computer-assisted extension of *SharpThirteen.md*. Use the definitions, geometric reductions, and error estimates in *TwoDirections.md*, *SharpTwelve.md*, and *SharpThirteen.md*. Write $f_j=(j+1)/(2j)$ and $G_j$ for the certified lower bound when at least two record lows occur after the origin. We use the earlier results only for smaller sizes. As before, work first in general position. The proof turns on a joint lower bound for two nested boxes when their numbers of record lows differ.

## 1. The two boxes

At the first record, the first vertical box of area $V$ is the left portion of the first horizontal box of area $W$. Their point counts are $j\le k$. At the last record exchange axes to get the same situation. The bounds below apply to the sum of covered areas in these two boxes in separate packings. Where $3\le j\le6$ and $7\le k\le11$ we strengthen the paired estimate from *SharpTwelve.md*. Elsewhere keep that estimate.

Normalize the large box to a unit square and put $\rho=V/W$. If the large box has a single internal record, use the common-coordinate quadratic from *SharpTwelve.md*. If both boxes have multiple records, use $VG_j+WG_k$. Suppose then that the small box has one internal record and the large box at least two. Let $(x,z)$ be the first nonorigin point measured in the large box. In the small box it has coordinates $(x/\rho,z)$. Its small-box contribution divided by W is at least
$$
s(x,z,\rho)=\max(x,\rho z)+C_j(\rho-x)(1-z),\qquad C_j=f_{j-1}.
$$

If the large box has at least **three** internal records, apply the argument of *SharpThirteen.md*, sections 1 and 2, using the at-least-three-strip estimate alone. The coefficients $c$ for $k=7,8,9,10,11$ are $.08,.06,.04,.03,.02$. The program computes the corresponding $P_k$ by the ordinary multi-strip calculation with coefficient $1+c$ on the largest origin area, including both collapse fallbacks. For $z\le0.8$ the resulting bound is
$$V(f_j-c/j-c^2/(4C_j))+WP_k.$$
If $z>0.8$, the small fraction exceeds $G_j$, so the already included form $VG_j+WG_k$ applies.

The next two sections treat **exactly two** internal records in the large box.

## 2. A linear lower bound for two internal records

Write the two records as $(x,z),(X,y)$. Since the small box has only one internal record, its nonorigin points all occur before the second record. Hence
$$0\le x\le\rho\le X\le1,\quad 0\le y\le z\le1.$$
Let J be the first vertical count in the large box and $l$ the second horizontal count. We have $J\ge j-1$, $l\ge1$, and $J+l\le k-1$ because these two boxes have disjoint anchor sets.

Write $Q(v,w;a,b)$ for the paired bound of *SharpTwelve.md* on two areas $v\le w$ with counts $a\le b$. It is an infimum of linear forms with coefficients between zero and one, and it dominates $vf_a+wf_b$. Use it on the **original, unclipped** boxes. The large-box fraction is at least
$$
D=\max(x,Xz,y)+\tfrac12 Q((X-x)(1-z),(1-x)(1-z);J,k-1-l)
 +\tfrac12 Q((z-y)(1-X),(1-y)(1-X);l,k-1-J).
$$

For each tested coefficient $K\le f_j$ we seek a uniform lower bound $L$ on
$$D+s(x,z,\rho)-K\rho.$$
This certifies the area sum $KV+LW$.

**Reduction in y.** Use $y=\min(z,\max(x,Xz))$. Below this value increasing y does not increase D. Above it the origin gain dominates the loss on the second pair, since both coefficients are at most one.

**Reduction in x and $\rho$.** We may take $x\le z$. Otherwise $y=z$ and decreasing x to z lowers the origin term at least as fast as the increase of the first pair. It also does not increase s. Now put $h=\min(X,z)$. For fixed $X,z$ the domain is $0\le x\le h$, $x\le\rho\le X$. Separate it by the lines $x=Xz$ and $x=\rho z$. On each resulting polygon the expression is concave in $(x,\rho)$ because the areas are affine there and Q is an infimum of linear forms. Its minimum is attained at a vertex. Those vertices are
$$
(0,0),\ (0,X),\ (Xz,X),\ (Xz,Xz),\ (h,h),\ (h,X).
$$
The second is no better for minimization than the first, since its extra contribution is $X[z+C_j(1-z)^2-K]\ge0$.

For $x=h$ we have $y=h$. In either orientation the two areas total $(1-h)^2$, and all counts are at most $k-2$. Thus D is at least $h+f_{k-2}(1-h)^2$. At $\rho=h$ the additional term is $h(1-K)$. At $\rho=X$, either $X=h$ or $z=h$. In the latter case $s-K\rho$ is affine in $\rho\in[h,1]$, with values $h(1-K)$ and $h+C_j(1-h)^2-K$ at the endpoints. The program minimizes the resulting two quadratics on $[0,1]$.

## 3. Checking the other vertices

For $(x,\rho)=(0,0),(Xz,X),(Xz,Xz)$, we have $y=Xz$. Check the grid $X,z\in\{0,1/R,\ldots,1\}$ with $R=100$. Independently rounding X and z to adjacent grid values with unchanged means keeps $Xz$ unbiased. With $x=Xz$, the four box areas are
$$X(1-z)^2,\quad(1-Xz)(1-z),\quad z(1-X)^2,\quad(1-Xz)(1-X).$$
Their expected increases are at most $1/(4R^2)$ each. At $x=0$ the first two have zero increase. The small-box term minus $K\rho$ is respectively zero, $X[z+C_j(1-z)^2-K]$, or $Xz(1-K)$. Its expected increase is at most $1/(4R^2)$. Evaluating the same linear forms at the rounded coordinates, then taking minima, shows that subtracting $2/R^2$ from the grid lower bound is conservative.

The routine `tighten` uses the previous paired estimate for these inner calculations. It checks $K=\lfloor10^8f_j\rfloor/10^8-u/1000$ for $0\le u\le100$ integral, selecting one valid pair $K,L$ per $j,k$. The selection weights are merely a heuristic. Each choice certifies its own bound. All alternatives in section 1 and this one enter a minimum in the outer calculation. In particular no maximization over the geometry is needed. The resulting estimate is still an infimum of linear forms with coefficients in $[0,1]$.

## 4. The outer fourteen-point test

With exactly two or three record lows use the improved estimate on both endpoint pairs and the ordinary bound on the middle strip if present. The product-equality reduction and the rounding corrections still apply. The two-strip grid has parameter 110 and the exactly-three-edge log grid uses parameter 72. In both cases each resulting pair dominates the weaker estimate with both coefficients $f_{12}$ for two strips, or $f_{11}$ for three strips. This follows from the count caps for the basic and common-point cases, and directly from the new coefficients in the output and the formula of section 1. Thus the small-origin-area cutoff for exactly three strips is valid. A collapse of two strips costs at least $f_{13}$ by the single-strip inequality.

**Collapse of three strips.** The endpoint opposite a merge retains its entire paired bound as in *SharpThirteen.md*. For the merging end, write $b_i=\lfloor 10^8 f_i\rfloor/10^8$ and $d_i=b_i$ except for $d_3=b_3-0.004$. Each linear form at the merging end dominates $Vd_j+Wb_k$. Indeed the ordinary and common-point bounds dominate the ordinary fractions in combination, and for each new form $aV+bW$ the program checks $b\ge b_k$ and $a+b\ge d_j+b_k$. These suffice because $V\le W$. Both count tables are nonincreasing. Therefore one may merge by taking maxima in each direction, retaining the d table on the small-box orientation of the merged end, then increasing counts at that end to restore a budget of twelve in each direction. The unchanged endpoint still has its smaller count no larger than its larger count. As in *SharpThirteen.md* this yields the two-strip calculation with one paired end. Another collapse uses the one-strip bound with count cap eleven, with coefficients at least $f_{12}$ even after rounding.

**Four or more strips.** Use the ordinary test with at least four edges. A collapse permits the ordinary at-least-three-strip calculation at size thirteen and, upon further collapse, the ordinary multi-strip calculation at size twelve from *SharpTwelve.txt*, or the single-strip fallback with at most eleven points in its child. None of these steps assumes that merged count lists are geometrically realizable.

| Case | Guaranteed fraction |
|---|---:|
| Two strips | .53597926 |
| Three strips | .53667462 |
| Three strips with a merge | .53696217 |
| Four or more strips | .53737340 |
| Four or more with a merge | .53749397 |

The minimum exceeds $15/28$. The one-strip argument therefore gives the sharp bound. The equality proof in *SharpTwelve.md* applies with the new strict gap, including for limiting configurations.

Compile with assertions enabled. The source uses scale $10^8$ for fraction outputs, 128-bit intermediate products in the quadratic checks, and conservative downward rounding for lower bounds.

```sh
clang++ -O3 -std=c++17 SharpFourteen.cpp -o sharp14
./sharp14 > check14.txt
diff -u SharpFourteen.txt check14.txt
```
