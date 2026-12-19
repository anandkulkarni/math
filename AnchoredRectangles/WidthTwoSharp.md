# Sharp anchored packing for every permutation avoiding 321

**Theorem.** Let $n$ distinct points of the closed unit square include the origin. If there are no three with strictly increasing abscissae and strictly decreasing ordinates, their maximum packing area is at least
$$f_n=\frac{n+1}{2n}.$$
Equality holds exactly for the points $(i/n,i/n)$, $0\le i<n$.

This is a computer-assisted refinement of *WidthTwo.md*. Its only inputs are the two-chain decomposition, chain estimate and two extension constructions proved in that note. The finite verification is in *WidthTwoSharp.cpp* and covers all $n$ by treating $n\ge100$ together. It uses no tabulated packing bounds.

## 1. Induction and two necessary inequalities

Start in general position. The origin alone is immediate. If the first nonorigin point $(a,b)$ is lowest, put $\lambda=\max(a,b)$. By induction the packing area is at least
$$
\lambda+f_{n-1}(1-a)(1-b)\ \ge\ \lambda+f_{n-1}(1-\lambda)^2
=f_n+f_{n-1}(\lambda-1/n)^2 .
$$
Equality requires $a=b=1/n$ and equality in the remaining box.

In the other case use the two records $(a,b),(c,d)$ of *WidthTwo.md* with $a<c$, $b>d$, and $b\ge c$ by reflection. Here $n\ge3$. Write
$$
L=1-b,\qquad W=1-c,\qquad D=1-b-c,\qquad A=\max(a,bc,d).
$$
Use the letters $P,Q,C$ for the **areas** of the two arms and central box,
$$P=(c-a)L,\qquad Q=(b-d)W,\qquad C=LW.$$
Their point counts are respectively $m,l,k$ with $m,l\ge1$ and $m+l+k=n-1$. The target excess after placing the largest origin rectangle is
$$
G=1+\rho-2A-P-Q-C,\qquad \rho=1/n .
$$
Write $\sigma_P=S_P/P$ and $\sigma_Q=S_Q/Q$ for the normalized chain bonuses. By (1) of *WidthTwo.md* and the strip construction, $1/m\le\sigma_P\le1$, and similarly for Q.

Suppose no packing exceeds $f_n$. Packing P independently and using induction in the right box, and then exchanging axes, gives
$$
P\sigma_P+\frac{Q+C}{n-1-m}\le G,\qquad
Q\sigma_Q+\frac{P+C}{n-1-l}\le G .\tag{1}
$$
We must have $A<c$. Otherwise $Q+C=W(1-d)\ge(1-A)^2$ and the origin and right box already give $A+f_{n-1}(1-A)^2\ge f_n$, leaving the positive area available in P.

Increasing $a,d$ to A with A held fixed increases G and decreases $P,Q$, preserving (1) with the original normalized bonuses. In those expressions now put
$$
G_A=bc-A(b+c)+\rho,\qquad P_A=(c-A)L,\qquad Q_A=(b-A)W.
$$
The implied upper bound $[G_A-(Q_A+C)/(n-1-m)]/P_A$ on $\sigma_P$ decreases as A increases. Its numerator is affine and at $A=c$ it equals $\rho-c^2-W^2/(n-1-m)<0$, by $c^2+W^2/(n-1-m)\ge1/(n-m)$. Exchanging axes gives the same conclusion for $\sigma_Q$, evaluating the affine numerator at $A=b$. Thus we may use in (1) the values at $A=bc$,
$$
P_0=cL^2,\qquad Q_0=bW^2,\qquad G_0=bcD+\rho.
$$
In particular
$$
\begin{aligned}
\sigma_P&\le s_P=\min\left(1,\frac{bD+\rho(1+bW)-(m+1)(Q_0+C)/(n(n-1-m)c)}{L^2}\right),\\
\sigma_Q&\le s_Q=\min\left(1,\frac{cD+\rho(1+cL)-(l+1)(P_0+C)/(n(n-1-l)b)}{W^2}\right).
\end{aligned}\tag{2}
$$
These follow by expanding $1-(Q_0+C)=c(1+bW)$ and its reflection. We exclude $s_P<1/m$ and $s_Q<1/l$.

A useful consequence of the second projected inequality, by Cauchy, is $(n-1)G_0\ge(\sqrt{Q_0}+\sqrt{P_0+C})^2$. Since $P_0+Q_0+C=1-2bc-bcD$, this becomes
$$
2W\sqrt{bL(1-bc)}+\rho\le nbcD+2bc .\tag{3}
$$
In particular $D+2\rho>0$.

## 2. Additional information from the mesh

For one arm of count m and area P, let $a_i,b_i$ denote its normalized gaps, and $\sigma_P$ its normalized bonus. Each gap vector sums to one and has squared norm at most $\sigma_P$. By Cauchy on all but one gap, every gap is at most
$$
F(s_P,m)=\min\left(1,\frac1m+\sqrt{(1-1/m)(s_P-1/m)}\right).
$$
Use $p=F(s_P,m)$ and $q=F(s_Q,l)$ as upper bounds on the last normalized vertical gap $\eta$ of P and horizontal gap $\xi$ of Q. Put $u=1-p$, $v=1-q$.

Recall $J_P/P=\sum_i a_i b_i$. Let $J_P'$ omit the last summand in the unnormalized $J_P$. Then
$$
\frac{J_P}{P}\ge\max(0,2/m-s_P),\qquad
\frac{J_P'}{P}\ge j_P=\max(0,2/(m+1)-s_P).\tag{4}
$$
For the first, expand $\sum_i(a_i+b_i)^2\ge4/m$. For the second use $\sum_{i<m}(a_i+b_i)^2+a_m^2+b_m^2\ge4/(m+1)$ with gaps numbered from 1. The bounds for Q use $l,s_Q$.

In applying the constructions we need upper bounds on $G-\lambda P+\mu Q$ for fixed coefficients in $[-1,1]$. Raising $a,d$ to A cannot decrease this expression since G increases by the total decrease in the arm areas. The resulting expression is affine in $A\in[bc,c]$. Define
$$
T(\lambda,\mu)=\max\big\{G_0-\lambda P_0+\mu Q_0,\ \rho-c^2+\mu(b-c)W\big\}.\tag{5}
$$
This is a valid upper bound from the two endpoints. The remaining tests use (5), keeping the dependence on A in the arm compensation.

## 3. Central extensions

Take the two packings of Section 3 of *WidthTwo.md*. Each retains at least the nonfinal part $J_P'$ or $J_Q'$ of the extra term in its pure-strip arm, even after shortening the last strip. By induction the central quadrants of total area $C(1-R)$ supply at least $C(1-R)(1+\kappa)/2$, where $\kappa=1/\max(1,k)$, since their individual counts are at most k. If $k=0$ the area is zero. Averaging the packings, we beat $f_n$ as soon as
$$
C(E_P+E_Q-R+\kappa(1-R))>T(j_P,-j_Q)=:T_0.\tag{6}
$$

Here is a convenient lower bound for the left side. If $4uv\ge pq$, define
$$
h=\max\{0,\min(1/5,\kappa/2,u/p-1/5,v/q-5/4)\}.
$$
Then it suffices that
$$
C(uv+hpq)>T_0.\tag{7}
$$
To see this, write $U=1-\eta$, $V=1-\xi$, $x=(t-U)/\eta$, $y=(r-V)/\xi$, using the central-box notation of *WidthTwo.md*, Section 3. Here $0\le x,y\le1$. The minimization there gives
$$
E_P+E_Q-R\ge UV+\eta\xi\left((r/\xi)x^2+(t/\eta)y^2-xy\right).
$$
For $h=0$ the bracket is nonnegative by $4rt\ge4uv\ge pq\ge\eta\xi$. Otherwise use $xy\le5x^2/4+y^2/5$ to bound the bracket below by $h(x^2+y^2)$. The quadrants include the corner of area $(1-t)(1-r)$ in normalized coordinates, so $1-R\ge\eta\xi(1-x)(1-y)$. Since $x^2+y^2+2(1-x)(1-y)=1+(x+y-1)^2$, the whole expression in (6) is at least $C(UV+h\eta\xi)$. The latter is at least $C(uv+hpq)$ by monotonicity in both gaps. Indeed $hp\le u$ and $hq\le v$.

We also get a lower bound on the actual gap $\eta$ whenever the target has not been exceeded. If $v>0$, take
$$
e=\max\left(0,1-\max\left\{\frac{T_0}{vC},\frac{q}{4-3q}\right\}\right).
$$
Then $\eta\ge e$, since otherwise $4(1-\eta)v>\eta q$ and $(1-\eta)vC>T_0$ would give (6) with $h=0$ using the tighter bound $\eta$ in place of p. Set $e=0$ for $v=0$. Consequently
$$
\sigma_P\ge\tau=
\begin{cases}
1/m & me\le1,\\
e^2+(1-e)^2/(m-1)&me>1,
\end{cases}\tag{8}
$$
by the mesh bound and Cauchy. The second case requires $m\ge2$.

## 4. Vertical extensions

Apply Section 4 of *WidthTwo.md*. The loss in the central box is at most $\xi+\eta\delta$, where $\delta$ is the largest nonfinal normalized horizontal gap of Q. For $l\ge2$ the following is an upper bound,
$$
H=\frac{1+p}{l}+
\sqrt{\left(s_Q-\frac1l\right)
\left(1+p^2-\frac{(1+p)^2}{l}\right)}.
$$
Indeed take the scalar product of the horizontal gap vector with the vector of weights $1,p$ on the final and chosen nonfinal gaps and zero elsewhere. Subtract the mean from each vector and apply Cauchy. This bounds $\xi+p\delta$.

The better strips in P gain $S_P/2$ over half of P. The vertical strips in Q give at least $(Q-S_Q)/2+J_Q$. Using (4), (5) and (8), we therefore exceed the target whenever
$$
C(1-2H)>T\left(\tau,s_Q-2\max(0,2/l-s_Q)\right).\tag{9}
$$
The second coefficient belongs to $[-1,1]$ because $1/l\le s_Q\le1$. In any count, including $l=1$ with $\delta=0$, a coarser bound on the loss is $\sqrt{2s_Q}$ by the mesh inequality. Since $S_Q\le G\le G_0$, a sufficient test in that case is
$$
\sqrt{2s_Q}+G_0/C<1/2.\tag{10}
$$

## 5. Removing the narrow end

The following estimates handle all $b\ge0.98$, and $b\ge7/8$ if $n\ge100$. Completing the square on the right side of (3) gives
$$
nbcD+2bc=nbc(L+2\rho-c)\le nb(L+2\rho)^2/4 .
$$
After expansion, whenever the denominator is positive we have
$$
\rho<\frac{bL^{3/2}}{8W\sqrt{b(1-bc)}-4b\sqrt L}.
$$
For $b\ge0.98$, first use $c<L+2\rho\le0.02+2/3<0.69$. Then $W>0.31$ and $1-bc\ge W$, giving denominator $>0.75$. Thus $\rho<0.2L$, $c<1.4L$, $W>0.97$. Since $cD\le L^2/4$, we get $G_0/C\le(L/4+0.2)/W<0.22$ and, dropping the negative correction in (2), $s_Q\le(L^2/4+0.2L(1+cL))/W^2<0.005$. This implies (10).

For $b\ge7/8$ and $n\ge100$, we have $c<L+0.02\le0.145$ and $W>0.855$. The denominator exceeds 4, so $\rho<0.09L$. The same estimates give $G_0/C<0.15$ and $s_Q<0.022$, again sufficient for (10).

## 6. Integer verification of the remaining inequalities

The routine `certify` in *WidthTwoSharp.cpp* recursively bisects closed intervals of $b,c$ and integer ranges of $m,l$. It enforces $c\le b$ and $m+l\le n-1$. For $3\le n<100$ it starts with $b,c\in[0,0.98]$ and $m,l\in[1,n-2]$. One more invocation, labeled $n=0$, covers every $n\ge100$ at once on $b,c\in[0,7/8]$.

Each branch either subdivides or eliminates its entire box by the inequalities above. Here are details on the interval bounds.

* In the code, lowercase $b,c$ are lower endpoints and uppercase $B,C$ are upper endpoints. Variables `pla,qla,qha,ca` bound $P_0$ below, $Q_0$ below and above, and the central area below. Variables `qca,qcb` bound $(b-c)W$ below and above. The code excludes $D+2\rho\le0$, $G_0\le0$, or impossible bounds in (2).
* It uses the smallest counts in the negative terms of (2) and the largest counts everywhere else except to bound $k$ above. The two mesh upper bounds $F,H$ are valid with a larger count by appending zero gaps to the vector before applying Cauchy. The lower bounds (4) and (8) remain valid by the same padding. Using larger counts in the negative term of (9) only weakens the test.
* In the unbounded range $n\ge100$, the code replaces $\rho$ by $1/100$ and drops the negative terms in (2). It takes $p=\sqrt{s_P}$, $q=\sqrt{s_Q}$, $h=j_P=j_Q=0$, $\tau=e^2$, $H=\sqrt{s_Q(1+p^2)}$ and the second coefficient in (9) equal to $s_Q$. These are valid directly by the squared mesh bounds.
* The code tests (7) under $4uv\ge pq$. The variable `G0` in the program is the upper bound on $T_0$ from (5). If the test fails it bounds e below as in Section 3 and tests (9) when the upper bound for $H$ is at most $1/2$. It skips (9) for finite ranges with maximum $l=1$. In an interval with maximum $l\ge2$ and actual $l=1$ one may still apply the bound by padding with zeros and taking $\delta=0$.
* All bounds use integers scaled by $10^8$, with floor or ceiling at each operation. The only floating point operation estimates a starting integer for a square root. The routine checks the upper bound by an integer square. Intermediate products fit signed 64-bit integers. The scaled multiplicands of `dn` and `up` are at most $6\cdot10^8$ in magnitude, the root argument before squaring at most $4\cdot10^{16}$, and the count corrections in (2) multiply at most $2\cdot10^8$ by $99\cdot10^8$. All other products have at least as much room.

A run with no arguments checks all cases. For example,

```sh
c++ -std=c++17 -O3 -fsanitize=undefined WidthTwoSharp.cpp -o WidthTwoSharp
./WidthTwoSharp
```

The result, saved in *WidthTwoSharp.txt*, is `PASS, 1299016 nodes`. The interval tests are strict at each use of (7) or (9). Thus in the two-record case some packing always exceeds $f_n$.

## 7. Ties and equality

The induction extends to ties as follows. A point on the right or top edge can be omitted, giving at least $f_{n-1}>f_n$ for $n\ge2$. Order the remaining points lexicographically by $(x,y)$, breaking height ties by increasing x. The resulting ranks still have no decreasing triple, since a strict inversion of ranks requires both original coordinates to be distinct. The one-record case works directly on these points. With two records we still have $a<c$ and $b>d$, so $P,Q,C$ are positive. Approximate by general-position points respecting both orders, keeping the origin fixed. The lower bounds from the chain and central and vertical constructions persist by compactness of the possible rectangle corners and continuity of the bounds. More explicitly, one can pass to limits in (1), (6) and the vertical packing estimate for the fixed point counts and fixed chain membership. The central quadrants have fixed combinatorial type along such a sequence. The final P height gap and Q width gap remain positive because there is no point on the top or right edge. For each approximating packing, any overlap of interiors or any point in an interior in the limit would persist in the sequence. The strict tests therefore apply also at tied coordinates.

Only the one-record recurrence can give equality. Equality there forces the point $(1/n,1/n)$ and a scaled copy of the equality configuration of size $n-1$, hence the stated diagonal. Conversely the rectangle at each diagonal point must stop by the next point in at least one coordinate, with $(1,1)$ appended at the end. The sum of the individual area bounds is $f_n$, attained by the vertical strips.

