# A finite calculation for 32 lower-left anchors

Anand Kulkarni, developed with OpenAI ChatGPT and Codex, 19 December 2026

**Proposed computer-assisted theorem.** For 32 distinct points in the closed unit square including the origin, there is a packing of area at least $0.500001$. Each rectangle has its prescribed point as lower left corner, lies in the square, has no input points in its interior and is interior-disjoint from the others. Zero areas are allowed. The previous bounds for smaller cardinalities exceed this value. The result is far below the conjectured sharp $33/64$ at 32.

This is a research draft. Its dependencies are the [earlier anchored-rectangle notes](https://github.com/anandkulkarni/math/tree/main/AnchoredRectangles), especially TwentyNine.md, Thirty.md, ThirtyOne.md and SharpFifteen.md. The calculation verifies numerical inequalities after geometric reductions. Those reductions require separate review. No Lean verification is claimed.

## 1. What is being computed

Use the notation and the general-position convention of ThirtyOne.md, Section 1. We recall the setup here. Normalize a box at its lower left anchor to the unit square. Order its Pareto-minimal nonanchor points $(x_i,h_i)$ by increasing abscissa. Their heights decrease. Write $m$ for their number and set $x_{m+1}=h_0=1$. The maximum empty area at the anchor is $A=\max_{0\le i\le m}x_{i+1}h_i$. In addition to this area one can pack the union of the records' northeast quadrants by either a vertical or horizontal partition. Average the guarantees on the two partitions. The areas and their intersections are

$$
 V_i=(x_{i+1}-x_i)(1-h_i),\quad
 W_i=(1-x_i)(h_{i-1}-h_i),\quad
 O_i=(x_{i+1}-x_i)(h_{i-1}-h_i).
$$

The two counts $j_i,k_i$ include the corresponding record, so each family sums to $N=n-1$. First and last pairs are nested. A child box has one record (single) or at least two (multiple), except for the trivial count one. Let $F_j$ denote a certified lower bound for count $j$, and $M$ the actual optimal fraction. A smaller nested box of relative area $\rho$ is a left strip of the larger after a possible reflection.

The program uses scale $S=10^8$, with area costs generally in units of $1/S^2$. A rational floor is a valid lower bound. We import the sharp values through 15 and the previous estimates for counts 16 to 31. The fixed array through 28 is only used by taking a maximum with the new computation. The new inner results must agree with the support targets in the array threshF, including when the targets are used in selecting candidate forms. The code does not assume these targets in the inner induction. The outer values at 29, 30 and 31 are $0.50077378,0.50015872,0.50003974$.

Use the same clipping at $A$ as in TwentyNine.md. For the inner calculation write $B$ for the clipped cost including the anchor, $D$ for the lost area, and $r=7/16$. Thus $M\ge B+rD$. The larger of the ordinary and paired clipped estimates can be used. Keep the ordinary test for $A\le1/20000$. At larger areas use the saturated record reduction and common random log shift in TwentyNine.md, with $H=82$, $\delta=\log(1+1/H)$, $\epsilon=1/(8H^2)$. Positive edges of the rounded path correspond to positive differences of rounded log coordinates. Costs are doubled before the average. A multiplier $\lambda\ge5\epsilon$ on the count excess allows an omitted pair of counts to contribute $2(\lambda-5\epsilon)$ after rounding error, rounded down. The path estimate holds in expectation, using the multiplier chosen at each terminal index.

## 2. Inner estimates and first-edge information

The old clipped and tilted profiles $P,L,L^{\rm mult}$ of ThirtyOne.md are computed with $c=0,.01,\ldots,.13$. For an inner nested pair with $2\le j\le8$ and $\max(7,j+1)\le k\le12$, substitute the four noncommon-record forms from SharpFifteen.txt, skipping the absent form for $j=2$. Their coefficients and count ranges are copied in load15. For the common record we may weaken the excess in SharpFifteen.md, Section 2, to $(1-C_j)z(1-z)$ where $C_j=j/(2(j-1))$. This follows from $C_k\ge1-C_j$ and $1-C_j(1-z)\ge(1-C_j)(1-z)$. Thus the small coefficient is at least $1/2-(1-C_j)/4$ and in fact at least $7/16$ because its diagonal part is at least $1/2+1/(2j)$ and $j\le 8$. For the old common-record formula through $j=12$ one may use the uniform bound
$$
 z+C_j(1-z)^2-(1-C_j)z(1-z)\ge \tfrac12(1-z+2z^2)\ge7/16.
$$
The large coefficient lies between its ordinary guarantee and one. Use exact $C_j$ in these mathematical bounds. The code floors the diagonal terms and uses a lower enclosure of $1-C_j$ in the nonnegative excess multiplied by $W-V$. The other inner pairs use the old profiles or ordinary estimates as in ThirtyOne.md.

For every paired inner form $\alpha V+\beta W$ with $V\le W$ we also have $\alpha+\beta\ge 2F_k$. For the common case use the two separate diagonal guarantees at equal areas. For the stored forms this is checked by the code, including the ordinary fallback slope threshold and the tilted profiles. Consequently the cost is at least $F_k(V+W)$, even when the small coefficient taken separately is less than $F_k$.

Use the refined samples of ThirtyOne.md, Section 2, now with $3\le j\le10$ and $12\le k\le28$. We use the inner pair estimate directly at $(3,12)$. For $j=3$ a small origin area $a>0.70$ guarantees at least $0.765$ in that box. In the single case use $a+\tfrac34(1-a)^2$. With two records the vertical boxes have one point each and fill their entire areas. The uncovered fraction is at most $2a-2a\sqrt a$, by bounding the missed staircase by $a(1-h_1)+x_2h_1+a(1-x_2)$ before subtracting the origin and maximizing over $x_2h_1\le a$. For this upper bound first clip both records at $a$, shrinking the filled union. Now $x_2,h_1\ge a$ and the expression increases in each variable up to $x_2h_1=a$. Use $x_2+h_1\ge2\sqrt a$. The claimed fraction follows by substitution at $a=0.70$ and monotonicity.

For the smaller single and larger multiple, retain the first-edge test in ThirtyOne.md, Section 2.2. The surviving first vertical count is at least $j-1$, and when lost it releases at least $j-2$ additional count units beyond the ordinary lost pair. The program can use a weaker unrestricted estimate when the clipped lower bound is already large. For a larger single at $j=3$ use just the ordinary child coefficients $F_2,F_{k-1}$ in the common-height quadratic. For $j\ge4$ use ThirtyOne.md, Section 2.3, without changes. These child tilted profiles are the ordinary profiles computed here, independently of whether a stronger child estimate was available.

For both multiple, at $k=12$ retain the old sampled estimate. At higher counts split by the number of large records. For at least three use ThirtyOne.md, Section 2.1. When only a single edge survives, at least two pairs have disappeared, so the variable triple credits a second pair at the same multiplier. The program can omit this strengthening. In each case we use one fixed clipped estimate before the random rounding. The profile choice at different rounding outcomes is legitimate because the inequality combining the smaller optimum and the larger clipping loss holds for every choice with identical left side. In particular no pathwise claim about the original packing is used.

In the inner computation some terminal indices are skipped using the origin cost. The multiple-only negative profile is separately checked for skipped indices at smaller sizes, by computing an explicit multiplier bound if the origin alone does not suffice. For $n\ge12$ and $t<\lfloor82/3\rfloor$, the origin exceeds the ordinary targets after corrections and the table seed $F_{n-2}+0.04$ (the extra margin in the code exceeds the rounding loss). Multiple-only negative profiles are queried only through count 10.

## 3. Two common records

The remaining case has exactly two records in the larger box and both in the smaller. Use the notation and the polygon reduction in SharpFifteen.md, Section 5. We spell out the change at the equal-width endpoint. In large coordinates write the two points as $(x,z),(X,y)$, $x\le X\le\rho,\ y\le z$. Both first vertical counts equal $J\le j-2$. With horizontal extent $w=1$ or $\rho$, and corresponding total count $n=k$ or $j$, the first and second pairs have small and large areas

$$
 ((X-x)(1-z),(w-x)(1-z)),\qquad
 ((w-X)(z-y),(w-X)(1-y)).
$$

Their count pairs are $(J,n-1-l),(l,n-1-J)$ for $1\le l\le n-1-J$. The origin area is $\max(x,Xz,wy)$. Use the inner pair forms of Section 2. Subtract $K\rho$ where $K=F_j+q/1000$, $0\le q\le50$. The same endpoint moves as in SharpFifteen apply because all pair coefficients are between zero and one. Whenever a bound by $F_{n-2}$ on both areas is needed it follows from the last paragraph about equal sums in Section 2, since both child counts are at most $n-2$.

At $\rho=1$ reduce to $x=y=h$ with $Xz\le h\le\min(X,z)$ as in that polygon reduction. At fixed $X,z$ minimize the concave lower bound at an endpoint of this interval. If $h=X$ or $h=z$, move the other of $X,z$ to $h$ or 1 by concavity. The result has $Xz=h$ or $x=y=X=z=h$. In the latter case the sum before subtracting $K$ is at least
$$
 2h+(F_{j-2}+F_{k-2})(1-h)^2\ge 2-1/(F_{j-2}+F_{k-2}).
$$
For $Xz=h$ minimize simultaneously over $X,z$ and $J$, allowing each box to minimize separately over $l$. This is joint in the source, with denominator 128. The lesser of this result and the preceding cap is denoted by $g$.

For completeness the other endpoints from SharpFifteen.md, Section 5 give either $F_{k-2}$ after subtraction or the grid $x=y=Xz,\rho=X$. The former uses $K\le2-2F_{k-2}$, checked for the selected form. On the latter grid the small box contributes at least $Xz+XF_{j-2}(1-z)^2$. The code minimizes the remaining expression over $X,z,J,l$ using denominator 140. It takes the minimum including $F_{k-2}$ and $g-K$. The candidate skipped by the early exit cannot improve any minimum because the change when varying $q$ is at most 0.05. If the selected large coefficient is below $F_k$ we use the separate ordinary estimates instead.

The grid error for each calculation is at most $1/R^2$ for denominator $R$. Round $X,z$ independently with means preserved. The terms $Xz$ and $KX$ are unbiased. Each paired area increases in expectation by at most $1/(4R^2)$ from the variance of one coordinate times a factor at most one. Each box has total coefficient weight at most two after averaging. Apply fixed supporting forms before rounding and use the minimum at the rounded points. This proves the stated direction of the correction.

Finally use the chord construction in ThirtyOne.md, Section 2.4. The minimum of the affine lower estimates is concave, so a chord of lower endpoint enclosures is valid on the corresponding sample interval. Taking the minimum of all extended chords is valid globally. The checked small coefficient range is $[7/16,0.70]$, with upper limit $0.80$ at $j=3$, and the large coefficient lies in $[F_k,0.70]$.

## 4. Outer calculation and crossing forms

Take $H=300$. Use the special treatment when $477\delta\le-\log A\le870\delta$ before rounding. This implies $A\le0.21$. Test both methods at the two transition indices. Elsewhere the outer computation uses the ordinary multiplier method of TwentyNine.md with the new nested estimates at the ends. Both computations keep the small-area bound of Section 1. Single records at the root use the ordinary quadratic with child $F_{31}$.

In the special interval activate the crossing treatment when both interior counts lie in $[4,14]$. Use ThirtyOne.md, Section 3, for two multiple boxes and for two singles sharing a distinguished point. For separated singles use Thirty.md, equation (1), with slope $0.079$ on both sides except that count 7 facing count 5 takes slope $0.032$. The gain on the overlap is the sum of the slopes times $O$. This change only decreases the necessary individual discount and maximum overlap coefficient.

For a tall multiple of count $j$ and a wide single of count $k$, write $V,W,O$ as above. Use $C=k/(2(k-1))$ and $f=(k+1)/(2k)$. If the distinguished point is in the intersection with coordinates $(u,z)$ normalized to the intersection, set $X=uO/W$. Partition $u$ into 80 intervals $[u_0,u_1]$ of equal length. For any
$$
 0\le c\le h\le\min(r(1-u_1),1-C)
$$
with $c$ in the profile grid, the multiple box contributes at least
$$
 P_j(c)V+(h-c)uO-hzO.
$$
This is the clipping argument of ThirtyOne.md, Section 3. Only at $h=c=0$ can $P_j(0)$ here be raised directly to $\max(P_j(0),F_j)$. In the wide box the cost less $hzO$ is minimized at $z=X$ because $h\le1-C$. Thus beyond the two terms $P_j(c)V+fW$ we have at least
$$
 W C(X-1/k)^2+(h-c)uO-hXO.
$$
Choose $g$ with $g+h-c\ge0$. Save $(g+h-c)u_0O$ and minimize the remaining quadratic in $X$ without constraints, obtaining the form
$$
 P_j(c)V+\left(f-\frac{g}{k}-\frac{g^2}{4C}\right)W+
 \left((g+h-c)u_0-\frac h k-\frac{(h^2+2gh)_+}{4C}\right)O.
$$
Here we used $O^2/W\le O$ for the penalty and dropped any positive quadratic gain. If the intersection has no other point, apply the last interval with $h=c=0$, $g\ge0$, since the normalized abscissa of the wide distinguished point is then at least $O/W$. Reflect for the other ordering. In checking $h\le1-C$ the program allows a unit for the floor of $C$. All divisions are conservative, including for negative $g$.

Choose one valid form per interval and take the minimum. A form may be removed when another is no greater on the three generating rays of $V,W\ge O\ge0$. The source checks the individual lower bounds $F_i-D_i(0.079)$, where $D_i(s)=s/i+s^2/(4C_i)$ with upward rounding, as well as the overlap and concavity constraints of Thirty.md. Hence the same clipping, merging and rounding proof applies.

## 5. End collapse and lost counts

Use the weighted collapse from ThirtyOne.md, Section 4, now for $4\le j\le10$ and $11\le K\le28$. At $K\ge12$ keep weight $0.35$ and the sampled nested forms. At $K=11$ use weight $0.14$, with the inner pair when available and otherwise ordinary. The two groups cannot overlap at size 32 by the same count argument. With the notation $a,B,\beta$ of that section, for $K=11$ the coefficient upper bounds one give $a\le0.6775$, $B\le0.6091$. Therefore
$$
 0.86(1-6/11)>0.21(a+B),\qquad
 1.14-a-0.14\beta\ge0.3225>
 \frac{0.21(0.6775+0.6091)^2}{4\cdot0.86(1-6/11)}.
$$
These are precisely the sufficient conditions for the two possible orders of the horizontal counts. Use the reflected operation at the right. This is applied before moving any coordinates.

The table lists the candidates in makeedge. Loss is a lower bound on the number of discarded count units charged to that edge. Orient a boundary so that the vertical role is the smaller nested area. Entries for broken coefficients refer to their own counts even after a merge.

| Kind | Cost | Loss |
| --- | --- | --- |
| 1 | Original nested end | 0 |
| 2 | Collapsed end in the stated count range | 2 |
| 3 | Ordinary end in that range | 3 |
| 4 | Ordinary end outside it | 2 |
| 5 | Ordinary interior | 2 when both counts are active, otherwise 0 |
| 6 | Discount on smaller boundary role or first interior role | 5 |
| 7 | Discount on larger boundary role or second interior role | 7 at boundary, 5 inside |
| 8 | Two discounts | 10 at boundary, 8 inside |
| 10 to 14 | Intact crossing pair | 2 at boundary, 0 inside |

Only counts from 4 to 14 can incur individual discounts. The justification for 1 to 6 and the intact crossing cases is ThirtyOne.md, Section 5. For the additional two units when a larger boundary role is discounted, consider the left end. In an abscissa merge the retained horizontal coefficient can come from an earlier member of the group. If from the original first member it is at least ordinary. For a discounted horizontal coefficient at the boundary the original first member must therefore have lost both entries, independently of the discarded partners of the surviving crossing coefficients. At the right end the corresponding vertical coefficient always comes from the last member of its group. If discounted at the boundary, the group containing the original last member disappeared after rounding. This again frees two independent units. A broken group has at least two lost entries, one of count at least four for each discount. With a single discount these are a partner of size at least four and an entry of size at least one. Neither is the extra lost boundary pair when that pair is needed, since the retained crossing coefficient has a partner in its own record and the other retained coefficient belongs to a different record. Different surviving groups use disjoint lost entries.

## 6. Finite path verification

When a rounded path has just one positive edge at a special index, $V=W=O=(1-A')^2$ at the rounded origin area $A'$. A combined coefficient of one suffices. For nested ends the code checks at least $2F_{30}$, including the collapse alternatives. For separately retained coefficients both are at least $1/2$. The multiple, separated and shared forms have the same required sum at equality. For mixed forms the minimum sum $\alpha+\beta+\gamma$ is $1.07105961$, reproducible by the supplementary check below. Since $A'>0.05$, after all rounding corrections the undoubled cost is at least
$$
 A'+(1-A')^2/2-(1+5N)/(8H^2)>0.500001 .
$$
Indeed there are at most $N$ original edges, each costing at most $10\epsilon$ in doubled units. This explains the exception for the direct edge in exact.

For two or more edges use the increasing integer path of TwentyNine.md. Set $\lambda_0=\lceil5\epsilon S\rceil/S$. Start with the doubled discounted origin and subtract $2N\lambda_0$. Add to each edge its cost plus $(j+k)\lambda_0$ minus the rounding correction. This is valid because the unused count units cover the rounding corrections on every zero edge. An edge consumes $j+k+$ loss units of the total budget $2N$. A lost unit is not paid for twice. Its only effect on cost is the missing positive multiplier.

First minimize using just total consumption. For each fixed log edge and each consumption, ec stores the least **multiplier-adjusted** cost before subtracting that edge's common error. The shortest path table dyn therefore gives an unrestricted lower bound. Interior edge costs agree after reflection and exchanging counts and orientations. This permits the in-memory symmetry cache, which stores only already computed values. The search then uses prefix minima over at most the remaining consumption to discard branches incapable of falling below the current threshold.

When necessary, enumerate paths in reverse with separate vertical and horizontal budgets $N$ and the same combined budget $2N$. At a right end exchange the two counts back. Each positive edge consumes at least two units. At the initial vertex allow leftover counts, with one exception. When both separate budgets are exhausted, no count whatsoever was lost, so all original pairs survive unchanged. If there are at least three edges and the first two pairs or the reflected last two satisfy the mandatory collapse test in Section 5, this is impossible. Such a collapse would already have released two units. This is the only endpoint exclusion in search. It has no effect on paths where counts are missing.

The final run checked all 394 special indices from 477 through 870 inclusive. Its final line was

~~~text
Size 32, single 50003973, multiple 50000100, guarantee 50000100
~~~

The program starts the exact search with threshold $0.500001$ and can stop refining a path that cannot beat it. Thus an output equal to the threshold is a lower certificate, not a claim of equality. For other terminal indices the simpler multiplier calculation suffices. The program checks every index up to the upper enclosure of the tiny-area cutoff and takes the minimum with the tiny-area and single-record bounds. Passing to the limit handles ties as in TwentyNine.md.

## 7. Reproduction

Compile with assertions enabled and a C++17 compiler supporting 128-bit integers. Run in this directory.

~~~sh
clang++ -std=c++17 -O3 ThirtyTwo.cpp -o verify
./verify > run.txt
cmp run.txt ThirtyTwo.txt
~~~

For the additional mixed-coefficient check, run the following script. It inserts a diagnostic immediately after constructing the mixed table and before the outer calculation. It needs no external data files.

~~~sh
python3 check_forms.py
~~~

The computed estimates are specific to this finite induction. They do not prove a uniform half bound or sharpness at 32.
