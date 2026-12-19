# Sharp anchored packing for thirteen points

**Theorem.** For thirteen points in the unit square including the origin, some lower-left anchored rectangle packing covers at least $7/13$. The equally spaced diagonal uniquely minimizes the optimum.

This computer-assisted extension uses the setup and log-grid estimates in *TwoDirections.md* and the nested-box estimate and count reductions in *SharpTwelve.md*. The code uses only the sharp fractions and auxiliary bounds through twelve points. Write $f_j=(j+1)/(2j)$ and take $G_j$ from the certified multi-strip column of *SharpTwelve.txt*. Here $m$ counts successive record lows after the origin. All estimates below are proved in general position, with the limiting argument of *SharpTwelve.md* applying at the end.

The new ingredient is a conditional bound on the larger of two nested boxes. Its leftmost point contains information that matters for both boxes.

## 1. Four auxiliary bounds

For a normalized box with $k$ points, $m\ge2$, and largest origin rectangle area $A$, write $B$ for the following lower bound on the optimum. Clip the record coordinates to be at least $A$, use the two-direction average, and **when $m=2$** use the paired estimate of *SharpTwelve.md* at both ends. All child guarantees are the previously proved sharp fractions and $G_j$. In particular, the calculation here uses no new conditional estimate recursively.

The code proves $B+cA\ge P_k$ with these constants.

| $k$ | $c$ | $m=2$ | $m\ge3$ | $P_k$ |
|---:|---:|---:|---:|---:|
| 7 | .08 | .59395867 | .61257186 | .59395867 |
| 8 | .06 | .57841597 | .59070461 | .57841597 |
| 9 | .04 | .56675914 | .57429749 | .56675914 |
| 10 | .03 | .55845143 | .56215587 | .55845143 |

This is the same calculation as for twelve points, replacing $A$ by $(1+c)A$ in the objective and its rounding term. The two-strip grid keeps the product unbiased. The small-$A$ estimate simply ignores $cA$. If the two-strip estimate collapses to one, both surviving count coefficients are bounded below by $f_{k-2}$ since the paired bound dominates the ordinary one. The fallback is the minimum of $(1+c)A+f_{k-2}(1-A)^2$. For $m\ge3$, a collapse leaves the ordinary multi-strip test on $k-1$ points with the same c, or a single strip with fraction $f_{k-3}$ by the count reduction. The source computes both fallbacks.

Let $M$ denote the actual optimum in that box and $(x,z)$ its leftmost nonorigin point. We claim that if $z\le0.8$, then
$$M\ge B+c(A-x)\ge P_k-cx.$$

Indeed each coefficient in any applicable linear form of the unscaled paired estimate is at least $3/8$. The smaller-box coefficient in the common-height formula is $z'+C_j(1-z')^2-(1-C_j)z'(1-z')$, where $C_j=j/[2(j-1)]$ and $0\le z'\le1$. Its first two terms total at least $1/2$ and the subtracted term is at most $1/8$. The larger-box coefficient is at least $1/2$. All other coefficients, including ordinary ones, are at least $1/2$. The vertical strips lose total width $A-x$ upon clipping, at original heights at least $1-z$. The first horizontal box alone loses at least $(A-x)(1-z)$ in area. Its coefficient is a larger-box coefficient or an ordinary one. Consequently the loss of the average is at least
$$\tfrac12(3/8+1/2)(A-x)(1-z)\ge0.0875(A-x).$$
An infimum of these linear forms preserves the same bound on the loss. This proves the claim as $c\le0.08$.

## 2. Two strips for thirteen points

Use the two-strip calculation from *SharpTwelve.md* with the following refinement for a nested pair of areas $V\le W$ and counts $3\le j\le5$ and $7\le k\le10$. Only the case where the large box has multiple internal record lows changes. Work in the orientation where the small box is the left part of the large one.

If the small box has multiple records, use $VG_j+WG_k$. The same bound works when the first point has height $z>0.8$ because the small origin can take a full-width rectangle of that height and $G_j<0.8$. In the remaining case the first point has coordinates $(u,z)$ in the small box and $(Vu/W,z)$ in the large box. The small box has one internal record, so its fraction is at least
$$u+C_j(1-u)^2=f_j+C_j(u-1/j)^2.$$
Section 1 applies to the large box. Completing the square in u gives the combined guarantee
$$V\left(f_j-c/j-c^2/(4C_j)\right)+WP_k.$$
Take the minimum over these alternatives and the usual common-point case. All coefficients are in $[0,1]$. At a collapse, the new coefficients are at least $f_{11}$, with downward floors checked in the code, and the unchanged cases dominate the ordinary bound. Hence the one-strip fallback uses $f_{11}$ and gives $f_{12}$. The grid parameter is 110. The resulting lower bound is **0.53862093**.

## 3. Three or more strips

For exactly three strips, strengthen the two endpoint pairs by the original common-point calculation of *SharpTwelve.md*, leaving the middle pair unmodified. These endpoint boxes are nested for any number of strips. The new profile refinement from Section 2 is disabled in this step.

If two adjacent records merge, the pair at the opposite endpoint is unchanged. In fact its small side length uses the height of the preceding record or the abscissa of the following record, and the merging rule retains just that coordinate. On the merging side use ordinary guarantees, taking maximum counts in each orientation. Restore the total to eleven in each direction by increasing counts only on that merged side. This gives the two-strip test with twelve points and only one paired endpoint. The paired count inequality $j\le k$ at the surviving end implies that the two smaller-box counts sum to at most eleven. The same endpoint reduction applies to this relaxed test. A further collapse uses the ordinary one-strip estimate. The one-paired-end test gives **0.54033899**.

Without a collapse, use the log grid of *TwoDirections.md* with $H=72$. Retain exactly three edges, allowing zero lengths after rounding. For a fixed terminal index L, the procedure `three` tabulates the corrected cost of a first edge of each length, minimizing over $1\le j\le k\le10$ with the common multiplier applied to the counts. By symmetry this also gives the last-edge cost. Try every $0\le p\le i\le L$ as the middle edge, with first length p and last length $L-i$. The two middle counts vary independently from 1 to 10. Every feasible list is covered by this relaxation. All paired coefficients lie in $[0,1]$, so the original rounding error bound applies without alteration. The result is **0.54025316**.

For at least four strips use the ordinary estimate, requiring at least four edges. Without a collapse the bound is **0.54273950**. If any records merge, at least three remain after the first merge. The ordinary estimate with at least three strips and eleven points besides the origin already gives **0.54297016** by the minimum-three column for size twelve in *SharpTwelve.txt*. That test only used the relaxed count budgets.

## 4. Conclusion and verification

Every multi-strip bound exceeds $7/13$. The one-strip case gives exactly that lower bound, and the strict gap in the other cases extends the equality argument of *SharpTwelve.md* unchanged.

Compile with assertions enabled. All fractions in the output have scale $10^8$.

```sh
clang++ -std=c++17 -O3 SharpThirteen.cpp -o sharp13
./sharp13 > check13.txt
diff -u SharpThirteen.txt check13.txt
```
