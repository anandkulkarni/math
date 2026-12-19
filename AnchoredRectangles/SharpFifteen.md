# Sharp anchored packing for fifteen points

**Proposed theorem.** The least possible optimal packing area for fifteen points in the unit square, including the origin, is $8/15$. The only minimizing configuration is the equally spaced diagonal.

This computer-assisted extension uses the packing definitions and notation in *TwoDirections.md*, the smaller sharp results in *SharpTwelve.md* through *SharpFourteen.md*, and the crossing and merging lemmas in *Thirty.md*. Work in general position until the last step. The source is *SharpFifteen.cpp* and the output is *SharpFifteen.txt*.

## 1. Ingredients

For a box with its own lower-left anchor count all points in the box, including that anchor. Let $m$ be the number of successive record lows after the anchor, measured in horizontal order, and $M$ the optimal covered area. We normalize to a unit square as necessary. With largest anchor rectangle of area $A$, the usual vertical and horizontal families of strips give
$$
 M\ \ge\ A+\tfrac12\sum_i(M_{V_i}+M_{W_i}).
$$
Each family partitions all the points other than the anchor, and $V_i,W_i$ will also denote areas. Each endpoint pair is nested. Exchange coordinates at the last endpoint, so in each instance the smaller box is the left portion of the larger one. The first vertical and last horizontal boxes have disjoint anchor sets when $m\ge2$.

Use $f_j=(j+1)/(2j)$ and $C_j=f_{j-1}$. Let $F_j$ denote the floor of $f_j$ to scale $S=10^8$, divided by $S$. Use $G_j$ from the certified multiple-record column of *SharpTwelve.txt* for $3\le j\le12$ and from *SharpThirteen.md* for $j=13$. Set $G_2=f_2$ for convenience. Write $Q(v,w;j,k)$ for a lower bound on the **sum** of two optima in nested boxes of areas $v\le w$ and counts $j\le k$.

The earlier nested estimates from *SharpTwelve.md* and *SharpFourteen.md* are denoted by $Q_{12}$ and $Q_{14}$. The latter changes the former only when $3\le j\le6,\ 7\le k\le11$. The function named old evaluates them with useProfile false or true respectively, using the printed coefficients of *SharpFourteen.txt*. Both are infima of linear forms with coefficients in $[0,1]$, with the large-box coefficient at least $F_k$. In the mathematical definition of $Q_{12}$ the ordinary fractions are the exact $f_j$. This bound dominates $f_jv+f_kw$. Floors in its numerical evaluation only weaken it.

We strengthen the estimate for
$$
 2\le j\le8,\qquad \max(7,j+1)\le k\le12 .
$$
Use $Q_{12}$ elsewhere. Within the stated range take a minimum over the following four alternatives, with the second omitted for $j=2$.

* One record in each box, handled by the exact common-height bound in Section 2.
* Exactly two records in each box, handled by case2 in Section 5.
* Two records in the large box and one in the small, handled by case1 in Section 4.
* At least three records in the large box, handled in Section 3.

The small box contains a prefix of the nonorigin points of the large box in horizontal order. This exhausts the cases. Normalize the large box to unit area and write $\rho=v/w$.

## 2. One common record

As in *SharpTwelve.md*, at fixed normalized height $z$ the sum has its lower bound at one of the two abscissa breakpoints. Keep the smaller of the two exact excesses, giving the following lower bound after restoring area units.
$$
 \min_{0\le z\le1}
 \left(v[z+C_j(1-z)^2]+w[z+C_k(1-z)^2]+(w-v)\gamma(z)\right),
\quad
 \gamma(z)=\min\{C_k z(1-z),\,z[1-C_j(1-z)]\}.
$$
The coefficients lie in $[0,1]$. Indeed, the subtracted excess in the smaller coefficient is at most $1/4$ and the larger coefficient is at most $z+C_k(1-z)$. The sum dominates $F_jv+F_kw$. The routine common evaluates the two quadratics separately, allowing $z\ge0$ in numerical lower bounds. In the possible linear case the slope is nonnegative. The common denominator $55440$ accommodates $2(j-1)$ for all relevant counts.

## 3. At least three records in the large box

Here we compute lower bounds $P_k(c)$ for $B+cA$ with $c=0,.02,.04,.06,.08,.10$. The clipped strip estimate $B$ in the large box uses $Q_{12}$ at both endpoints for exactly three records. For four or more it uses ordinary fractions throughout. The routine three handles exactly three strips by the calculation in *SharpThirteen.md*, with $1+c$ on the origin term. If an endpoint merges, use the one-paired-end test on $k-1$ points as in that proof. After another merge the single-strip child coefficient is at least $F_{k-3}$. For at least four strips apply the ordinary path test with at least four edges. Successive merges allow the ordinary tests with at least three strips on $k-1$ points, then two on $k-2$ points, then the single-strip estimate with $F_{k-4}$. This follows by taking the maximum of the two counts in each orientation on a merge. Each count total decreases by at least one. A single-strip fallback of coefficient $F$ gives
$$
 \min_{0\le A\le1}\big((1+c)A+F(1-A)^2\big)
 =F-\frac{(2F-1-c)_+^2}{4F}.
$$
All auxiliary log tests use $H=48$ and cutoff $1/2000$. The one-paired-end grid uses denominator 140. As in *SharpThirteen.md*, $Q_{12}$ dominates ordinary fractions, so the small-$A$ test applies to $B$ itself.

If the small box has one record, let its normalized first nonorigin point be $(u,z)$, so the same point in the large box is $(\rho u,z)$. For
$z\le1-16c/7$ the clipping loss argument of *SharpThirteen.md* gives
$$
 M_{\rm large}\ge B+(7/16)(1-z)(A-\rho u)
 \ge P_k(c)-c\rho u .
$$
The first inequality uses a vertical coefficient at least $3/8$ on every lost width and a horizontal coefficient at least $1/2$ on the first horizontal box. The small box contributes at least $\rho[f_j+C_j(u-1/j)^2]$. Completing the square and restoring units gives the first of two forms
$$
 \left(F_j-c/j-c^2/(4C_j)\right)v+P_k(c)w ,
 \qquad G_jv+P_k(0)w .
$$
For larger $z$ the second applies because $1-16c/7\ge G_j$ in every tested case. The second also applies when the small box has multiple records. Take the lesser of the two forms. The choice of $c$ is a heuristic, with each choice separately valid.

## 4. Two records in the large box and one in the small box

Write the large-box records as $(x,z),(X,y)$. Then $x\le\rho\le X$, $y\le z$. The two anchor terms are
$$
 A=\max(x,Xz,y),\qquad A_s=\max(x,\rho z).
$$
Let $J$ and $l$ be the first vertical and second horizontal counts in the large box. Then $J\ge j-1$, $l\ge1$, $J+l\le k-1$. Define the pairs
$$
 (v_1,w_1)=((X-x)(1-z),(1-x)(1-z)),\quad
 (v_2,w_2)=((z-y)(1-X),(1-y)(1-X)).
$$
Their count pairs are $(J,k-1-l)$ and $(l,k-1-J)$. Write $Q_i$ for $Q_{14}$ on pair $i$ with those counts, and $u=(\rho-x)(1-z)$ for the small-box child area.

The small-box child is a left portion of **both** first-pair boxes with the same lower-left anchor. Thus the combined optimum is at least
$$
 A+A_s+\tfrac12(Q_2+D),
$$
where either of the following choices is valid.
$$
 D=Q_1+2F_{j-1}u,\qquad
 D=Q_{14}(u,v_1;j-1,J)+Q_{14}(u,w_1;j-1,k-1-l).
$$
Indeed, the two terms of the latter use the small child optimum twice, exactly as required by the averaging. We certify a linear form $K\rho+L$ by subtracting $K\rho$ and bounding the remainder below. The program may choose either mode for each $J,l,K$ after minimizing it over all geometries.

Take $y=\min(z,\max(x,Xz))$ as in *SharpFourteen.md*. Increasing $y$ below that value costs no origin area, while decreasing it above that value saves at least as much on the origin as any increase of the second pair. If $x>z$, take $y=z$ and reduce $x$ to $z$. The two origins decrease at total rate two and the other terms rise at rate at most $2(1-z)$. Put $h=\min(X,z)$. At fixed $X,z$ split the domain $0\le x\le h,\ x\le\rho\le X$ along $x=Xz$ and $x=\rho z$. All box areas are affine in $(x,\rho)$ within each cell. The infimum of affine forms is concave, so a minimum occurs among
$$
 (x,\rho)=(0,0),(0,X),(Xz,Xz),(Xz,X),(h,h),(h,X).
$$
At $x=h$ also $y=h$. If $X=h$, vary $z$ to $h$ or 1 by concavity. If $z=h$, vary $(X,\rho)$ to the vertices of $h\le\rho\le X\le1$ by the same argument. This leaves four one-variable tests and the first four two-variable tests.

The routine case1 takes $K=F_j-q/1000$, $0\le q\le40$. The grid in $X,z$ or $h$ has denominator 100. Round independent variables to adjacent grid points preserving their means. For the first four vertices the origin terms and $\rho$ are unbiased. The original four areas and the small child area each increase in expectation by at most $1/(4R^2)$ for denominator $R$, since they are affine or of the forms $X(1-z)^2,(1-Xz)(1-z)$ and their reflections. The one-variable tests use at most $(1-h)^2$ for the quadratic terms and have the same error bound. Applying the same linear forms as at the continuous minimum uses total coefficient weight at most three. Thus subtracting $1/R^2$ covers the error.

## 5. Both boxes have exactly two records

Here $x\le X\le\rho$, $y\le z$, and both boxes have the same two records. The small anchor area becomes $A_s=\max(x,Xz,\rho y)$. Use the two-pair formula from Section 4 with $Q_{12}$ in the large box. Use the analogous formula in the small box, replacing only the horizontal extent 1 by $\rho$ and the counts by the small-box counts. Both first vertical counts equal $J\le j-2$. The second horizontal counts may differ. Subtract $K\rho$ from the sum, where $K=F_j+q/1000$ for $0\le q\le50$, and seek a lower bound $L$ for the difference.

We may assume
$$
 Xz\le x\le\min(X,z),\qquad x\le y\le\min(z,x/\rho).
$$
Indeed, raise $x$ to $Xz$ if necessary, costing no origin area. If $x>z$, set $y=z$ and decrease $x$ to $z$ as in Section 4. Increase $y$ to $x$ if smaller, again costing no origin area. When $\rho y>x$, increase $x$ to $\min(X,\rho y)$ at no origin cost. If still $\rho y>x=X$, reduce $y$ to $X/\rho$. This saves origin area at rate $1+\rho$ while the second pairs gain at most $1+\rho-2X$. Zero denominators are handled by continuity.

At fixed $\rho,X,z$, the two origin terms are now $y,x$. Concavity in $(x,y)$ reduces to the vertices of the displayed polygon. The following endpoint bounds will recur.

* At $\rho=1$ the difference is at least $G_j+G_k-K$. Each sum of an origin and two paired terms has the multiple-record bound of *SharpTwelve.md* on these relaxed geometries. Indeed $Q_{12}$ dominates the basic estimate, the paired calculation applies for any counts satisfying its stated constraints, and clipping or further endpoint moves can only lower the estimate. Thus both the basic and paired lower bounds hold.
* At $\rho=X=x=0$ the difference is at least $F_{k-2}$ from the large box alone. Its area estimate is at least $y+F_{k-2}(1-y)$.
* At $x=y=X=z=\rho=h$ the difference is at least $h(2-K)+F_{k-2}(1-h)^2\ge F_{k-2}$ since $K\le 2-2F_{k-2}$.

We list all vertices, including coincident ones. Each further endpoint move below uses concavity because the areas and selected origin terms are affine in the indicated variables.

1. At $x=y=Xz$ move $\rho$ to 1 or $X$. At $\rho=X$ the small box contributes at least $Xz+XF_{j-2}(1-z)^2$, since only the first pair has nonzero area. Add the large-box formula, subtract $KX$, and minimize by the grid below.
2. At $x=Xz,\ y=Xz/\rho$ set $a=X/\rho$ and hold $a,z$ fixed. All terms before taking infima are affine in $\rho$ between 0 and 1. The endpoint bounds suffice.
3. At $x=y=h=\min(X,z)$, if $X=h$, move $\rho$ to 1 or $h$. At $\rho=h$ the small origin contributes $h$, and the large box gives at least $h+F_{k-2}(1-h)^2$ since each family's total area is $(1-h)^2$. If $z=h$ instead, move $(X,\rho)$ to a vertex of $h\le X\le\rho\le1$.
4. At $x=X,\ y=X/\rho$ take $a=X/\rho\le z$ and vary $\rho$ as in item 2.
5. At $x=\rho z,\ y=z$ move $X$ to $\rho z$ or $\rho$, reducing to items 4 or 2.
6. At $x=X,\ y=z$ with $X\le z$ and $\rho z\le X$, move $\rho$ to $X/z$ or $X$. The first endpoint is item 4. At the second the difference is at least $X(1-K)+z+F_{k-2}(1-X)(1-z)$. Its minimum for $z\ge X$ occurs at $z=X$ and is at least $F_{k-2}$.

The routine case2 checks the only remaining grid in item 1 using $R=100$, all $1\le J\le j-2$ and $1\le l\le k-1-J$. The small second horizontal count has dropped out. The same independent rounding as in Section 4 costs at most $1/R^2$. This proves the second two-record form.

In the output the four successive pairs of coefficients in a pair row correspond to Section 4, Section 5, and the two forms of Section 3, with zeros for the omitted Section 5 test. Each is rounded down conservatively. All coefficients are in $[0,1]$, with the large coefficient at least $F_k$. Their sums are at least $1.08$.

## 6. Outer calculation for fifteen points

The one-record case follows from the sharp fourteen-point result. With exactly two records, use the new endpoint estimate and the two-strip grid of *SharpTwelve.md* with $R=300$. A collapse to one strip retains at least $F_{13}$ on the two areas in combination for each pair. For each new linear form this follows from the sum check and the large coefficient bound, since $v\le w$, and the common and unchanged estimates dominate the ordinary bounds. The one-strip value therefore exceeds $0.5357$.

For $m\ge3$ use the ordinary path test with minimum two edges in the tails $T=-\log A\notin[1.15,3.05]$. Use $H=50$ and check terminal indices at most 59 or at least 151. For the central interval use $H=200$ and check indices from $1.1H$ to $3.2H$. These ranges include both possible rounded indices because $1/(H+1)\le\log(1+1/H)\le1/H$. Choose the method before moving coordinates. The ordinary tail collapse to one strip is covered by the same $F_{13}$ bound. Below $A=1/2000$, use the ordinary estimate $F_{15-m}-((m+1)F_{15-m}-1)/2000$ directly by bounding each staircase loss by $A$.

For the central interval use the new nested forms at the first and last record. At interior records use the crossing estimates of *Thirty.md* with $d=0.062$ and counts between 4 and 12. If either count is outside this range use the ordinary fractions. For a multiple-record box use $G_j$ and the ordinary fraction on its partner, omitting the refinements for mixed pairs. If both are single-record boxes keep the shared and separated estimates (2) and (3) there. In particular the separated estimate is
$$
 (F_j-D_j)V+(F_k-D_k)W+2dO,\qquad
 D_j=d/j+d^2/(4C_j),
$$
where $O$ is the overlap and the code rounds the discounts up.

The same clipping, endpoint moves and merge rules from *Thirty.md* apply. The endpoint forms have positive coefficients, and a small nested coefficient cannot survive alone during a merge. Any isolated large nested coefficient is at least ordinary. An isolated crossing coefficient that needs the discount $D_j$ has lost an opposite count of at least four. All surviving counts are at most 12. Log rounding uses $\epsilon=1/(8H^2)$ and the usual correction $\epsilon(X+Y+8AR)$ for each edge in the notation of *TwoDirections.md*. In the following paragraphs we count only strictly positive edges after rounding.

**At least three positive edges.** The routine opt2 is the path test of *Thirty.md* retaining the positive-edge count capped at three. For an omitted pair of counts charge $q=2(\lambda-5\epsilon)$ in doubled penalized units with $\lambda\ge5\epsilon$. A zero edge costs at most $10\epsilon$ in correction. Original boundaries retain the nested estimate. Intact interior pairs use the crossing calculation and, if now at a boundary, a charge $q$ for the lost boundary. The merged ordinary alternative has charge $q$. For each discounted isolated coefficient instead charge $2q$ from its discarded opposite count. These charges are covered by disjoint discarded entries as in *Thirty.md*. No extra cost for a direct edge is needed because this test counts at least three positive edges.

**One positive edge.** Its two equal areas are $(1-A)^2$. The average of their coefficients is at least $.54$. This holds for intact nested pairs by the sum check and count cap, and for ordinary or intact crossing pairs because $O=V=W$ and $2d$ exceeds the combined discounts. With one isolated discount the opposite retained count is at most ten. With two discounts both counts are at most ten. The routine init checks $F_j-D_j+F_{10}\ge1.08$ for active $j$ and $F_j-D_j\ge.54$ for $j\le10$. Subtract $71\epsilon$ for all corrections, including at most fourteen edges and the origin. The all-zero case is easier because the rounded origin area is one.

**Two positive edges.** Use a separate two-dimensional minimization to keep both count budgets. Write $X,Y$ for the two-strip parameters as in *SharpTwelve.md*, now at the rounded geometry. Then $A=XY$ and the smaller and larger areas of the first pair are
$$
 v=X(1-Y)^2,\quad w=(1-XY)(1-Y).
$$
Swap $X,Y$ for the last pair. At either end the overlap equals $v$. For each pair with counts $j,k$ in small, large order, consider the following five classes, recording guaranteed discarded counts in those orientations.

| Class | Cost before log corrections | Discarded counts |
|---|---|---|
| 0 | Intact nested bound, $j\le k$ | $(0,0)$ |
| 1 | Ordinary, or the lesser of ordinary and separated if both active | $(1,1)$ |
| 2 | Ordinary less $D_jv$ for active $j$ | $(1,4)$ |
| 3 | Ordinary less $D_kw$ for active $k$ | $(4,1)$ |
| 4 | Ordinary less both discounts, both active | $(4,4)$ |

Class 1 covers merged ordinary pairs and intact interior pairs now at an end. Shared and multiple terms dominate ordinary there. A broken pair discards at least one entry in each orientation, and every isolated discount needs four opposite counts. The two end groups are disjoint. If an intact interior pair is now at an end, its lost exterior end is available for its charge. Reverse the lost orientations for the last pair and sum, imposing at least one omission in each orientation since $m\ge3$. Subtract the resulting amounts from the separate budgets of fourteen. The routine reduce2 minimizes over these budgets using two-dimensional prefix minima. The restriction $X\le Y$ is by reflection.

The log correction, in undoubled area units, for the origin and both positive edges totals
$$
 \epsilon\left(A+1+(X+Y)/2+4A(X+Y)\right).
$$
Each zero edge has two exponential coordinates in $[0,1]$ of product $A$ and hence of sum at most $1+A$. Its correction is at most $\epsilon(1+9A)/2$. There are at most $(28-\sum(j+k))/2$ such edges, where the sum uses the two retained pairs. The routine charges this upper bound by adding the retained-count terms to each pair and subtracting the full budget term. The resulting corrections are subtracted polynomials with nonnegative coefficients. Thus rounding $X,Y$ independently to denominator 340 with preserved means can only help those corrections. The two-strip grid subtraction $1/(2R^2)$ remains sufficient because every remaining area coefficient is in $[0,1]$, including the separated form after substituting $O=v$.

## 7. Results

| Case | Lower bound |
|---|---:|
| Exactly two records, two-strip grid | .53337281 |
| Three or more, one surviving edge | .53681515 |
| Three or more, two surviving edges | .53335985 |
| Three or more, at least three surviving edges | .53350000 |
| Ordinary tail test | .53350000 |

The two path searches stop once they reach $.5335$. The minimum exceeds $8/15$ strictly, so *SharpTwelve.md*, Section 4, gives both the sharp result and uniqueness by the one-strip argument and passage to limits. This includes input ties and boundary points.

The integer checks use scale $10^8$ and 128-bit intermediate products for rational quadratics. The auxiliary profile rows print $P_k(c)$ in order of increasing $c$. Reproduce with assertions enabled. A build with undefined-behavior sanitization and CHECK_ENUM gave identical output. This verifies the finite calculations subject to the geometric reductions above.

~~~sh
clang++ -std=c++17 -O3 SharpFifteen.cpp -o sharp15
./sharp15 > check15.txt
diff -u SharpFifteen.txt check15.txt
~~~

