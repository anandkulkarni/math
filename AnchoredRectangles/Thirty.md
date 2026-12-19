# A half-area packing for at most thirty points

**Proposed theorem.** Given at most 30 points of the unit square including the origin, one can pack axis-aligned rectangles of total area at least $0.50015872$, with one lower-left anchor at each point. The interiors are pairwise disjoint and contain no point of the set.

This computer-assisted argument uses *Thirty.cpp* and the earlier notes in this directory. It concerns Freedman's anchored rectangle packing conjecture. The exact minimum for size 30 and the conjecture for arbitrary sizes remain unresolved by this argument.

## What changes at thirty

The two packings in *TwentyNine.md* cut the same northeast staircase in different directions. The first and last records each give a nested pair of boxes. The middle records give crossing pairs. A near-worst packing for a tall box and a near-worst packing for a wide box face a common constraint. Whenever both have a unique point minimal in both coordinates after their anchor, either that point is the same in the two boxes or the intersection contains no other point at all. The following estimates exploit this dichotomy.

Read *TwentyNine.md* for the definitions of the optimum $M$, origin area $A$, count bounds $f_j$, clipped lower estimate $B$, profiles $P_j(c),L_j(c)$, and record coordinates. This calculation recomputes those profiles with log grid parameter $H=74$ and cutoff $1/20000$. We use the exact sharp single-box guarantees for sizes 13 and 14 from *SharpThirteen.md* and *SharpFourteen.md*. At those two sizes the independent sharp result improves $f_n$ only. The code continues to use its own lower bound on $B+cA$ for the profiles. In particular the columns labeled single and multiple need not reach the independent sharp result.

Up to size 29 the rest of the calculation is as in *TwentyNine.md*. At size 30 write $\delta=\log(75/74)$ and $T=-\log A$. Use the crossing estimates below when $103\delta\le T\le192\delta$, and the preceding calculation outside that interval. Indeed $103=\lfloor1.4H\rfloor$ and $192=\lfloor2.6H\rfloor$. Choose the estimate **before** moving coordinates and rounding. The terminal grid indices 103 and 192 are each checked with both estimates. Thus either possible rounding of T is covered.

## 1. Two crossing boxes

At an interior record let the areas of its vertical and horizontal boxes be $V,W$ and let $O$ be their intersection area. They start at the same anchor. Give the intersection unit width and unit height by rescaling, so the two rectangles become
$$[0,1]\times[0,V/O],\qquad [0,W/O]\times[0,1].$$
Both contain exactly the same points in the overlap. Use general position, and take limits as in *TwentyNine.md*. These are two different packings, so there is no requirement that rectangles chosen in one avoid rectangles in the other.

With counts $j,k$ including the anchor, use the ordinary bound $Vf_j+Wf_k$ unless **both** are between 4 and 12. In that range put
$$C_j=\frac j{2(j-1)},\quad f_j=\frac{j+1}{2j},\quad
g_j=C_j-f_j=\frac1{2j(j-1)},\qquad D_j(t)=t/j+t^2/(4C_j).$$
Use $d=0.062$ and $\ell=0.04$. In each box a single internal record means that one point other than the anchor is simultaneously leftmost and lowest. Call a box multiple if it has at least two internal records.

A single box of count j whose distinguished point has normalized coordinates $(a,b)$ covers fraction at least
$$b_j(a,b)=\max(a,b)+C_j(1-a)(1-b).$$
At fixed a this is minimized at $a=b$, and the same holds at fixed b. For either coordinate $t$ it therefore guarantees
$$f_j+C_j(t-1/j)^2\ \ge\ f_j+s t-D_j(s)\quad(s\ge0). \tag{1}$$

**Both multiple.** Use $V P_j(0)+W P_k(0)$.

**Both single, with a point besides the anchor in the intersection.** Each distinguished point lies in the intersection because it is weakly southwest of that point. Both are consequently the same point $(u,z)$. The sum of the two optimal covered areas is at least
$$Vf_j+Wf_k+g_j(V-O)+g_k(W-O).\tag{2}$$

To prove this, divide the sum by O. Put $a=V/O-1$, $b=W/O-1$, $c=C_j$, $e=C_k$. The first single-box contribution less $ac$ is
$$\max(u,z-au)+a(1-c)u+c(1-u)(1-z).$$
The corresponding second contribution less $be$ is obtained by swapping u and z, a and b, and c and e. If $u\le z$, the maximum in the first expression is at least the convex combination $cu+(1-c)(z-au)$. The second maximum is at least z. Thus the sum after subtraction is at least
$$cu+(2-c)z+(c+e)(1-u)(1-z).$$
For fixed z minimize this affine expression in u at 0 or z. At 0 it is at least $c+e$ since $2-2c-e\ge0$. At z it is at least $f_j+f_k$ by the two separate diagonal quadratics. The other ordering is symmetric. Restoring $ac+be$ proves (2).

**Both single, empty intersection after removing the anchor.** The normalized height in the tall box is at least $O/V$, while the normalized abscissa in the wide box is at least $O/W$. Applying (1) gives
$$V(f_j-D_j(d))+W(f_k-D_k(d))+2dO.\tag{3}$$

**Tall box multiple, wide box single.** When there is a point in the overlap besides the anchor, the wide box's distinguished point $(u,z)$ in intersection coordinates lies in the overlap. If $u\le0.9$, the area lost by clipping the tall box in its normalized units is at least
$$(1-u)(A_V-zO/V)_+,$$
where $A_V$ is its normalized largest origin area. This follows from the northeast quadrant of that point alone. The clipping credit of *TwentyNine.md* is at least $7/16$ times the loss, and $(7/16)(1-u)\ge\ell$. Thus the tall box gives at least $V P_j(\ell)-\ell zO$. The wide box has normalized height z, so apply (1) with $s=\ell O/W$ and use $W D_k(s)\le O D_k(\ell)$. Adding gives
$$V P_j(\ell)+Wf_k-O D_k(\ell).\tag{4}$$

If $u>0.9$ or there is no point besides the anchor in the intersection, the normalized abscissa in the wide box is at least $0.9 O/W$. Hence (1) gives the combined estimate
$$V P_j(0)+W(f_k-D_k(d))+0.9dO.\tag{5}$$
For a single tall box and multiple wide box interchange V and W and their counts.

Take the least over all applicable forms, including both mixed orderings. In the program the two sides of each form are minimized separately after adding their count penalties. The mode numbers 0 through 4 in the function named cross correspond to the multiple, shared, separated, adjusted multiple, and compensated single terms. In (5) the adjustment subtracts $0.1dO$ from the separated term's $dO$.

## 2. Geometry and omitted counts

Every chosen form has the shape $\alpha V+\beta W+\gamma O$. Here
$$O=(x_{i+1}-x_i)(h_{i-1}-h_i).$$
When both counts are active, $\alpha,\beta$ lie between $1/2$ and 1, and $|\gamma|\le0.124$. Increasing coordinates below A to A shrinks each actual box by intersecting it with $[A,1]^2$. In particular the decrease in O is no more than the sum of the decreases in V and W. Thus clipping does not increase the selected cost, even when $\gamma$ is negative. No clipping credit is needed at size 30. The profiles used **inside** (4) were calculated without crossing terms.

Fix a minimizing choice of forms. Each is affine in each individual record abscissa. At fixed A use the endpoint moves of *TwentyNine.md*, keeping heights fixed between merges. We spell out the merge rule because arbitrary replacement by independent ordinary coefficients would lose the argument.

Suppose successive records have equal abscissae. Only the last has potentially nonzero vertical-box width. All horizontal boxes in the group have the same width $w$. Their heights partition the total drop. On each earlier horizontal box the coefficient is simply $\beta_i$. For the last box it is $\beta_i+\gamma_i b/w$, where b is the last vertical-box width, because its overlap is b times its horizontal-box height. If $w=0$ all these terms vanish. Put the entire height drop on the least expensive of these choices, and keep the last vertical coefficient. This is a lower bound for the group cost. Retaining the lowest record height preserves feasibility and the neighboring groups' areas.

If the last horizontal coefficient wins, retain its entire form evaluated at the merged areas, including the new overlap. If an earlier one wins, retain only that horizontal coefficient and the last vertical coefficient, with no overlap term. This procedure may be repeated at subsequent merges. In the second case each retained coefficient still has its own original count and its original partner is discarded. No discarded count can be used twice. At the ends the small coefficient of a nested pair cannot survive alone. The first vertical width vanishes in a merge involving the first record, and the last horizontal coefficient can survive only together with the last vertical one. A retained large coefficient is at least ordinary, by *TwentyNine.md*.

Any separately surviving coefficient of a crossing form of count j is at least $f_j-D_j(d)$, using the computed floor of $f_j$ and the upper enclosure for the discount. This follows immediately from (2) through (5) and $P_j(0),P_j(\ell)$ being at least the stored ordinary bound. If this discount is needed then the discarded partner had **at least four points**, since only pairs with both counts in $[4,12]$ receive crossing estimates. Two separate discounts correspond to two different discarded partners. This is the extra information that permits useful estimates after a merge.

The process leaves a saturated list, $x_{i+1}h_i=A$, and a selection of retained counts. Perform logarithmic rounding as in *TwentyNine.md*. With $\epsilon=1/(8H^2)$ and multiplier $\lambda\ge5\epsilon$, let $q=2(\lambda-5\epsilon)$, rounded down as in the code. This is what two omitted counts can contribute to the doubled, penalized cost. Each zero edge costs at most $10\epsilon$ in rounding correction and releases at least two counts. Its remaining credit is at least q. Merges release counts without incurring a zero-edge correction.

The dynamic program allows the following choices after omitting zero edges.

* An intact original end has the nested estimate, which may itself be ordinary. An intact original interior pair has the crossing estimate from Section 1, ordinary when either count lies outside the active range.
* An intact interior pair now at a boundary pays q for the disappeared boundary. A merged group can instead use ordinary coefficients with charge q for at least one omitted pair.
* For a broken pair, either or both orientations can have a discount, each at charge $2q$ for its own four discarded counts. The other orientation, if undiscounted, uses an ordinary coefficient. These choices have no additional boundary charge.
* If just one positive edge remains, the program charges an extra q, starting from the ordinary cost or the nested cost, whichever is less. At equal areas either orientation can play the smaller role. An intact interior pair now needs two charges q in total, covered by the two lost ends. A surviving discount implies at least one original interior record, so $m\ge3$. Among the $2(m-1)$ discarded count entries, after reserving one entry of size at least four per discount, at least two entries remain to pay the extra q. The code's direct-edge adjustment is nonpositive apart from the extra q, and may weaken these estimates further.

All charges are paid within the respective groups or by adjacent lost ends. If all edges vanish, the origin shortcut covers terminal index zero. A relaxed candidate with no corresponding geometric input can only decrease the minimum.

## 3. Rounding the intersection

Use the log-grid notation in *TwentyNine.md*. For consecutive log coordinates $p,q'$ put $X=e^{q'-T}$, $Y=e^{-p}$, $R=e^{p-q'}$. Then $XY=A/R$ and
$$V=(X-A)(1-R),\quad W=(Y-A)(1-R),\quad O=A/R+AR-2A.$$
The complete edge form is
$$\alpha X+\beta Y-\alpha XR-\beta YR-(\alpha+\beta+2\gamma)A
+(\alpha+\beta+\gamma)AR+\gamma A/R.$$
For all chosen forms $\alpha+\beta+2\gamma\ge0$ and $\alpha+\beta+\gamma\le2$. The logarithms of $AR$ and $A/R$ each have range length at most $2\delta$ under common rounding. If $\gamma>0$ then $4\gamma\le2-\alpha-\beta$. In (3) one has $\gamma=2d$ and $\alpha,\beta\le5/8$. In (5) one has $\gamma=0.9d$, one coefficient at most $5/8$ and the other at most one. Consequently, since $A/R=XY\le\min(X,Y)$,
$$4\gamma_+ A/R\le(1-\alpha)X+(1-\beta)Y.$$
The same Jensen error subtraction $\epsilon(X+Y+8AR)$ per edge therefore remains valid. It is at most $10\epsilon$ also on zero edges, as used above.

The lower and upper powers in the source are x and z. The lower bound on O multiplies the nonnegative lower bounds of the differences $X-XR$ and $Y-YR$, and the upper bound uses upper differences. For the gain in (2) use the positive part of the lower area minus the upper overlap. For (4) a term $f_k W-D_k(\ell)O$ is evaluated with lower area w and the smaller of w and the upper overlap. This is safe because $f_k\ge D_k(\ell)$ and $O\le W$. In (3) and (5) use the lower overlap. The code's correction for the factor 0.9 is exact in its integer scale. All these grid evaluations are lower bounds on the fixed forms used before rounding.

## 4. Verification

The output is in units of $10^{-8}$. At 29 points the revised calculation gives 0.50077378. At 30 points the one-record bound is 0.50077258 and the multiple-record bound is 0.50015872. The calculation checks that the guarantees are nonincreasing and at least half. As in the earlier notes the origin singleton gives 1, and compactness extends the bounds to ties and boundary points.

Run the following commands in the archive directory with assertions enabled. The optional CHECK_ENUM build compares every ordinary inner count minimization with direct enumeration. The multiplier selection is a search heuristic. Only the value of each tried multiplier is used for certification.

```sh
clang++ -std=c++17 -O3 -DCHECK_ENUM Thirty.cpp -o verify30
./verify30 > reproduced30.txt
diff -u Thirty.txt reproduced30.txt
```

The ordinary build, the CHECK_ENUM build and a build with Clang's undefined-behavior sanitizer produced identical output. These checks concern the finite calculations. The geometric reductions require mathematical review. No Lean verification or priority claim is implied.

