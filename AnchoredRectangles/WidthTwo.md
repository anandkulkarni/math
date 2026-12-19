# Half coverage for all permutations avoiding 321

**Proposed theorem.** Let a finite set in the unit square include the origin. Suppose the nonorigin points, read from left to right, have no three strictly decreasing heights, with all coordinates in general position. Then they admit an interior-disjoint, interior-empty lower-left anchored rectangle packing covering at least half the square. Equivalently the nonorigin points are the union of two increasing chains, with arbitrary interleaving. The conclusion also holds for limits of such configurations.

This proof is analytic. It uses the elementary chain estimate from *Runs.md*, proved again below for convenience. The condition differs from a bound on the number of descents. For instance, swapping every other consecutive pair in an increasing permutation gives arbitrarily many descents while preserving the hypothesis.

## 1. A chain estimate

For an increasing chain in a box of width $U$ and height $H$, write the points in local coordinates, beginning with the lower left corner. Append the upper right corner as a final vertex. With increments $\Delta x_i,\Delta y_i$ put

$$e_i=(H-y_i)\Delta x_i-(U-x_i)\Delta y_i,\qquad
S=\sum_i (|e_i|+\Delta x_i\Delta y_i),\qquad
J=\sum_i\Delta x_i\Delta y_i.$$

At each point choose between its full-height strip of width $\Delta x_i$ and its full-width strip of height $\Delta y_i$. Choices are independent because each strip stops at the next point in at least one coordinate. The two candidate areas sum to the decrease of the remaining northeast quadrant area plus $\Delta x_i\Delta y_i$. Taking the larger separately at each point therefore gives $(UH+S)/2$. Taking only horizontal strips, or only vertical ones, gives at least $(UH-S)/2+J$.

We also need the two mesh estimates
$$
\sum_i(\Delta x_i/U)^2\le S/(UH),\qquad
\sum_i(\Delta y_i/H)^2\le S/(UH). \tag{1}
$$
Normalize to the unit square. Write $a_i=\Delta x_i$, $b_i=\Delta y_i$, $B_i=1-y_i$ and $C_i=(1-x_i)/B_i$, assigning the final vertex the preceding value of C. Then $C_0=1$ and $e_i=(C_i-C_{i+1})B_iB_{i+1}$. Expanding $a_i=C_i B_i-C_{i+1}B_{i+1}$ gives
$$
\sum_i(b_i-a_i)b_i=
\sum_i(C_{i+1}-C_i)\left(B_{i+1}b_i-\sum_{k>i}b_k^2\right).
$$
The absolute value of the bracket is at most $B_i B_{i+1}$ since $\sum_{k>i}b_k^2\le B_{i+1}^2$. This proves the second inequality, and the first follows on exchanging axes.

## 2. Two arms and a central box

Induct on the point count, using affine normalizations of boxes. The origin alone is immediate. If the first nonorigin point $(a,b)$ is lowest, take an origin rectangle of area $\max(a,b)$ together with half of the box based at $(a,b)$ by induction. This suffices because $2\max(a,b)\ge a+b-ab$.

Otherwise the successive record lows are exactly $(a,b),(c,d)$, where $a<c$ and $b>d$. There cannot be a third. By reflecting across the diagonal assume $b\ge c$. The largest origin rectangle has area
$$A=\max(a,bc,d).$$
It is disjoint in interior from both northeast quadrants based at the two records. We use it throughout.

Write $U=c-a$, $V=b-d$, $L=1-b$, $W=1-c$. Split the union of those quadrants into three boxes.

* The left arm $[a,c]\times[b,1]$ has dimensions $U,L$ and points P beginning at $(a,b)$.
* The bottom arm $[c,1]\times[d,b]$ has dimensions $W,V$ and points Q beginning at $(c,d)$.
* The central box $[c,1]\times[b,1]$ has dimensions $W,L$.

Assign cut edges to the right or above. P is increasing since any descent there would be followed by the lower point $(c,d)$. Q is increasing since any descent there would be preceded by the higher point $(a,b)$. More generally the record highs of the entire sequence form one increasing chain, and the remaining points form another. Indeed a descent among the latter two points would follow a point above the first of them. P belongs to the first chain and Q to the second. This also proves the equivalence in the theorem, since a decreasing triple cannot lie in two increasing chains.

Let $S_P,S_Q$ be the two quantities of Section 1. Put
$$
g=1-2A-UL-WV-WL=aL+bc+dW-2A .
$$
Packing P independently and applying induction in the whole right box based at $(c,d)$ suffices if $S_P\ge g$. The analogous horizontal decomposition suffices if $S_Q\ge g$. Hence assume
$$S_P<g,\quad S_Q<g,\quad 0<g\le bc-A(b+c)\le bcD,\qquad D=1-b-c.$$
In particular $A<\min(b,c)$. Define
$$
p=\frac{\sqrt{bD}}L,\qquad q=\frac{\sqrt{cD}}W,\qquad Z=\frac{bcD}{WL}.
$$
The two mesh sums for P are each less than $p^2$, and those for Q each less than $q^2$. Indeed
$$
\frac{S_P}{UL}<\frac{bc-A(b+c)}{(c-A)L}
\le \frac{bD}{L^2},
$$
since the middle expression decreases with A and $A\ge bc$. The analogous bound holds for Q by reflection. In central-box units let $\eta$ be the remaining height from the last P point to the top, and $\xi$ the remaining width from the last Q point to the right. These are respectively their normalized last vertical and horizontal gaps. Thus $\eta\le p$ and $\xi\le q$.

Three numerical inequalities will suffice:
$$
q\le p,\qquad pq\le1/4,\qquad Z\le1/(6\sqrt3)<1/10 .\tag{2}
$$
The first uses $b\ge c$. With $w=\sqrt{bc}$ we have $D\le1-2w$ and $WL=D+w^2$, so
$$
pq=\frac{wD}{D+w^2}\le\frac{w(1-2w)}{(1-w)^2}\le\frac14
$$
by $(1-3w)^2\ge0$. Finally $D+bc\ge2\sqrt{bcD}$ and $bcD\le1/27$. In particular $q\le1/2$.

## 3. Extending either arm when $p\le4/5$

Use coordinates normalized to the central box. All central points are in the two increasing chains above. Each point of the first chain there has height at least $1-\eta$ and each of the second has abscissa at least $1-\xi$. Consequently the union of their northeast quadrants can be written as the union of the quadrants based at
$$
(s,t),\ (r,z),\qquad 0\le s\le r\le1,\quad 0\le z\le t\le1,\quad
t\ge1-\eta,\quad r\ge1-\xi .
$$
To see this, take the first central point of each chain. If incomparable, the first chain's point must be the upper left one, since a later record high exceeds all previous heights. If a quadrant is redundant or the chain absent, replace it by an empty quadrant. For a sole first-chain quadrant use $r=1,z=t$, for a sole second-chain quadrant use $s=r,t=1$, and if both are absent put all parameters equal to one.

The fraction of the central box outside that union is
$$
R=s(1-t)+rt+(1-r)z.
$$
By induction we can cover half the union. For two genuine quadrants, split at abscissa r into two boxes rooted at the respective points. All induced subsequences still avoid 321 and both are smaller than the original set. We use this same contribution in two packings.

First take the better strips in Q and horizontal strips in P. Extend every P strip except the last rightwards through the central box to normalized abscissa r. Those strips lie below normalized height t. The last P strip can either reach abscissa s and go all the way to the top or reach abscissa r and stop at normalized height t. In the second option its loss inside P is at most the last term of $J_P$, since $1-t\le\eta$. The two options together thus provide at least $(UL-S_P)/2$ inside P plus $WL E_P$ outside it, where
$$
E_P=\max\{r(1-\eta)+s\eta,rt\}.
$$
All extensions avoid the interiors of the central quadrants. Reflecting gives the other packing, with P using its better strips, Q using vertical strips, and
$$
E_Q=\max\{t(1-\xi)+z\xi,rt\}.
$$
Averaging the two packings cancels $S_P,S_Q$. The required inequality is exactly $WL(E_P+E_Q-R)\ge g$.

Put $u=1-\eta$, $v=1-\xi$. For fixed r and t the minimum of $E_P-s(1-t)$ on $0\le s\le r$ is at $s=r(t-u)/\eta$, since the two slopes are $-(1-t)$ and $\eta-(1-t)$. Similarly minimize $E_Q-z(1-r)$ at $z=t(r-v)/\xi$. Therefore, writing $\alpha=t-u$ and $\beta=r-v$,
$$
\begin{aligned}
E_P+E_Q-R
&\ge rt-r(1-t)\alpha/\eta-t(1-r)\beta/\xi\\
&=uv-\alpha\beta+r\alpha^2/\eta+t\beta^2/\xi\ge uv .
\end{aligned}
$$
The last step uses $4rt\ge4uv\ge4/10>\eta\xi$, since $u\ge1/5$, $v\ge1/2$ and (2) holds. In particular $E_P+E_Q-R\ge1/10>Z\ge g/(WL)$, as needed.

## 4. Vertical extensions when $p>4/5$

Use the better strips in P. The last P rectangle fills the whole remaining corner of that arm. Extend it to the right as far as the next record high, or to the right edge if there is none. Use vertical strips to the top for all subsequent record highs, each reaching the next one or the right edge. On the central box this covers everything above a nondecreasing step function $h(x)$ on $[c,1]$, the height of the latest record high. Its total increase is at most $\eta L$. All other points in this box lie below that function, so none is covered in its interior.

Take the vertical strips in Q. Extend every one except the last upwards to $h(x_i)$, where $x_i$ is its starting abscissa. This stays below the step function. No central point other than a record high occurs before the last Q abscissa $x_*$, since the nonrecord points are increasing. Thus the extensions are empty and interior-disjoint. Any central nonrecord point can take a zero rectangle.

On $[c,x_*]$ the uncovered area inside the central box is
$$
\sum_{i\text{ before last in Q}}\int_{x_i}^{x_{i+1}}(h(x)-h(x_i))\,dx
\le W\sqrt{q^2-\xi^2}\ \eta L.
$$
Indeed (1) bounds each nonfinal Q width by $W\sqrt{q^2-\xi^2}$, and the increases of h sum to at most $\eta L$. To the right of $x_*$ charge the entire area $\xi WL$ as uncovered. Hence the lost fraction of the central box is at most
$$
\xi+\eta\sqrt{q^2-\xi^2}\le q\sqrt{1+p^2}
=pq\sqrt{1+1/p^2}<\sqrt{41}/16.
$$
This is less than $1/2-Z$ by (2), since $\sqrt{41}/16+1/(6\sqrt3)<1/2$. The resulting area exceeds
$$
A+(UL+S_P)/2+(WV-S_Q)/2+WL(1/2+Z)\ \ge\ 1/2
$$
using $S_Q<g\le WL Z$. This completes the induction.

Limits follow by compactness of the list of upper-right corners. Any overlap of interiors or any point in a limiting interior would persist under a sufficiently small perturbation.

