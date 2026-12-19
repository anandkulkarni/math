# Exact threshold for extending the weighted chain bound to mountains

For a set of anchors containing the origin, let $F(s)$ denote the maximum absolute packed area in $[0,s]\times[0,1]$ and set $E(s)=2F(s)-s$. The rectangles have lower left corners at anchors, pairwise disjoint interiors, and no anchor in their interior. A mountain means that the heights of the nonorigin anchors, read from left to right, increase and then decrease. Either part may be empty. Distinct coordinates are assumed throughout, with cut edges treated by limits.

**Theorem.** Let $\sqrt3/2\le\mu\le1$ and $0<u\le v$. For any mountain,
$$
 E(u)+\mu E(v)\ge H(u,v),\qquad
 H(u,v)=\frac{u(v-u)}v-\frac{v-u}{uv}\,(u-\alpha v)_+^2,
 \qquad \alpha=1-\sqrt{1-\mu}.
$$
The two packings can be chosen separately. The right hand side is sharp for every pair of widths by the increasing-chain result in `Results/ManyWindows.md`. For each $0<\mu<\sqrt3/2$ this bound fails on some mountains, even ones with only a single descent, as shown in `WeightedBarrier.md`.

At $\mu=1$ this gives the symmetric nested inequality $E(u)+E(v)\ge u(v-u)/v$ without a computer check.

## 1. Scalar estimates

Throughout write $\beta=\mu^2/(1+\mu)$. The threshold in the theorem is exactly the condition $\alpha^2\ge\beta$. We use $\alpha>3/5$ and, more precisely, $\alpha\ge(3-\sqrt3)/2>1/\sqrt e$. Here $e$ denotes the base of the natural logarithm. Elementary bounds $27/10<e<3$ suffice.

Put $Q(u,v)=\mu(v-u)-H(u,v)$. At fixed $n=v-u\ge0$,
$$
H(x,x+n)=
\begin{cases}
xn/(x+n), & x/(x+n)\le\alpha,\\
\mu n-\alpha^2 n^2/x,& x/(x+n)\ge\alpha .
\end{cases}
$$
This is increasing and concave in x with derivative at most one. The values and first derivatives agree at the join. At zero width use continuous values. The function $x Q(x,x+n)$ is increasing in x, with nonincreasing derivative
$$
 n\left[\left(\frac{n}{x+n}\right)^2-(1-\mu)\right]_+ .
$$

We will use two estimates on the change of Q. For $1/2\le r\le1$ and $t\ge1$,
$$
 r[Q(r,t)-Q(r,1)]\ge \beta\log^2 t. \tag{1}
$$
To prove this, differentiate with respect to t and multiply by t. If $r/t\ge\alpha$, the left derivative times t is $2\alpha^2t(t-r)\ge 2\beta\log t$. Otherwise it is $r(\mu t-r^2/t)$, concave in r. On $1/2\le r\le\min(1,\alpha t)$ check the endpoints. At $r=1/2$ use
$$\tfrac12(\mu t-1/(4t))\ge\tfrac12\mu(t-1/t)\ge\mu\log t\ge2\beta\log t.$$
At $r=\alpha t$ the preceding branch applies. At $r=1$ and $t\ge1/\alpha$ the difference $\mu t-1/t-2\beta\log t$ is nondecreasing and was already nonnegative at the join. This proves (1). In particular, by scaling the case $r=1$,
$$
 Q(u,v)\ge \beta u\log^2(v/u). \tag{2}
$$

For $0<r\le1/2$ and $1\le t\le e$ we use
$$
 C(r)[Q(r,t)-Q(r,1)]\ge\mu^2\log^2t,
 \qquad C(r)=\mu-r+3r^2-r^3. \tag{3}
$$
Indeed $Q(r,t)-Q(r,1)=(t-1)(\mu-r^2/t)$. Cauchy–Schwarz gives $\log^2 t\le(t-1)^2/t\le 2(t-1)/3$. So it suffices that
$$
 C(r)(\mu-r^2)-2\mu^2/3
 =\mu^2/3-\mu r(1-2r)+(1-\mu)r^3-r^4(3-r)\ge0.
$$
For $r\le2/5$ use $1/4-1/8-3(2/5)^4>0$. For $2/5\le r\le1/2$ use $1/4-2/25-5/32>0$.

## 2. The first record low and its tail

We induct on the number of anchors, proving single-window half coverage first at each stage. With just the origin both claims are immediate. Let $(p,q)$ be the first nonorigin anchor. Find the first subsequent anchor below height q, or take the right edge of the largest window if absent. Rescale x to make this position 1. Thus $0<p\le1$. All subsequent anchors from 1 onward form a descending sequence. In $[p,1]\times[q,1]$ we have a smaller mountain rooted at $(p,q)$.

For a window ending at $s\ge1$, use a largest empty origin rectangle of area $A\ge\max(p,q)$, a packing in the smaller mountain, and a vertical strip reaching the top from each tail anchor to the next one or to s. The origin rectangle cannot overlap any of these in their interiors, since it would contain the corresponding anchor. The area left uncovered in the tail strips is at most
$$
 L_s(A)=\int_1^s\min(q,A/x)\,dx,
$$
because each tail height times the following abscissa is at most A. We will use
$$
 A-L_s(A)\ge
 \begin{cases}
 q(1-\log s)+(1-\log s)(p-q)_+, &1\le s\le e,\\
 q(1-s/e), &s\ge e.
 \end{cases} \tag{4}
$$
For the first bound use $L_s(A)\le A\log s$. For the second, writing $z=A/q\ge1$, one has $(A-L_s(A))/q=1+z\log(z/s)$ up to $z=s$, and $z-s+1$ beyond it. The minimum is at $s/e$. The case $q=0$ follows directly.

By single-window induction the construction gives
$$ E(s)\ge s-1-p-q+pq+2(A-L_s(A)). \tag{5} $$
For $s\le e$ insert (4) and minimize over p. The minimum occurs at $p=q$ or 1, giving respectively $s-1+q^2-2q\log s$ and $s-2\log s$. For $s\ge e$ use (4) and $p\le1$. We obtain
$$ E(s)\ge
 \begin{cases}
 s-1-\log^2s,&1\le s\le e,\\
 s(1-2/e),&s\ge e.
 \end{cases} \tag{6}
$$
This proves single-window half coverage because $\log^2 s\le(s-1)^2/s$. It is enough to apply this argument separately to any desired outer window, rescaling afresh.

Write the two window widths in these coordinates as $r\le t$, so $t\ge1$.

## 3. Both windows reach the tail

Suppose $1\le r\le t\le e$. Add the bounds (5) with weights $1,\mu$, insert (4), and minimize over p. At $p=1$ we get at least $(r+\mu t)(1-2/e)\ge t/4\ge H(r,t)$, using $\log s/s\le1/e$ and $r/t\ge1/e$. At $p=q$, minimizing the quadratic in q gives
$$ E(r)+\mu E(t)\ge r-1+\mu(t-1)-\frac{(\log r+\mu\log t)^2}{1+\mu}.$$
This is at least $H(r,t)$ by (2). Indeed
$$
 (\log r+\mu\log t)^2\le(1+\mu)^2(r-1)+\mu^2 r\log^2(t/r),
$$
since $\log^2 r+[2\mu/(1+\mu)]\log r\log(t/r)\le\log r\log t\le r-1$.

If $t\ge e$ and $r\ge5/4$, (6) gives $E(r)\ge4r/25$ and $\mu E(t)\ge2t/9$. These suffice since $4z/25+2/9\ge z(1-z)$ for $0\le z\le1$. For $1\le r\le5/4$ use (4) in (5) at t. The resulting lower bound on the weighted sum has slope at least $\mu(1-2/e)\ge2/9$ in t, whereas $H(r,t)$ has slope $r^2/t^2\le25/(16e^2)<2/9$. At $t=e$ the two formulas of (4) coincide, so the preceding proof applies there.

## 4. The inner window ends before the tail

Let $r\le1$. If $r\le p$ use full coverage in the inner window and half in the outer. Otherwise the smaller mountain has widths $r-p$ and $1-p$. In the inner window the origin rectangle contributes at least $\max(p,rq)$. Applying the induction hypothesis in the smaller mountain, with factor $1-q$ for its height, reduces the claim to
$$
 B(p,q)+\mu(t-1)+2\mu(A-q-L_t(A))+H(r,1)-H(r,t)\ge0, \tag{7}
$$
where $A\ge\max(p,q)$ and
$$
 B(p,q)=|p-rq|+\mu(q-p)+(1+\mu)pq
       +(1-q)H(r-p,1-p)-H(r,1).
$$

We first show that it suffices to check
$$ B(p,q)+Q(r,t)-Q(r,1)\ge2\mu q\log t,\qquad 1\le t\le e, \tag{8} $$
at $p=rq$ and, only when $q\le q_0=\mu/(2+\mu)$, at $p=\min(q,r)$.

On $p\le rq$ the function B is nonincreasing. On $p\ge rq$ it is concave with slope at least $-\mu+(2+\mu)q$, by Section 1. If $q\ge q_0$, the minimum is at $rq$. For $t\le e$ apply (4) to obtain (8). For $t\ge e$ apply the second bound of (4). The resulting left side in (7) is nondecreasing in t because $\mu(1-2q/e)\ge2/9>1/e^2\ge\partial_t H(r,t)$, so $t=e$ suffices.

Now $q\le q_0$. Put $T=\exp((1+q/q_0)/2)\in[\sqrt e,e]$. For fixed A, the left side of (7) is nondecreasing for $t\ge T$, since $\partial_t L_t(A)\le q$ and
$$
 \partial_t H(r,t)=r^2/t^2\le1/T^2\le\mu(1-2q).
$$
The last inequality follows from concavity of $\log[\mu(1-2q)]+1+q/q_0$ and its positive endpoint values. Equation (7) is an algebraic inequality for all $A\ge\max(p,q)$, so the comparison does not require A to be the origin maximum in the reduced window.

For $1\le t\le T$, inserting (4) in (7) yields the left side of (8) minus its right side, plus $2\mu(1-\log t)(p-q)_+$. This expression is nondecreasing for $p\ge q$ since its slope is at least $\mu(1-2\log t)+(2+\mu)q\ge0$. On $rq\le p\le\min(q,r)$ use concavity, and for $p\le rq$ use monotonicity. This proves the reduction.

## 5. The endpoint checks

At $p=q\le r$ we have $B(p,q)\ge(1+\mu)q^2$. Indeed the difference is
$$
 (1-r)\left[\frac{(r-\alpha)_+^2}{r}
   -\frac{(r-\alpha-(1-\alpha)q)_+^2}{r-q}\right]\ge0,
$$
since $(r-\alpha)_+\le r(1-\alpha)$. Use limits at $r=q$. At $p=r\le q\le q_0$ one has $r<\alpha$ and
$$
 B(p,q)-(1+\mu)q^2=(q-r)[\mu-r-(1+\mu)q]\ge0.
$$
In either case (8) follows by completing the square. For $r\ge1/2$ use (1), and for $r\le1/2$ use (3) and $C(r)\le1+\mu$.

Finally take $p=rq$. Then
$$
 B(p,q)=(1+\mu)r q^2+Q(r,1)-(1-q)Q(r(1-q),1-rq).
$$
For $r\ge1/2$ the final difference is nonnegative by monotonicity of $x Q(x,x+1-r)$. Equation (1) and completing the square give (8). For $r\le1/2$ the derivative from Section 1 shows that this difference is at least $q(1-r)(\mu-2r+r^2)$. Since $q\ge q^2$ this yields $B(p,q)\ge C(r)q^2$, so (3) proves (8). This completes the induction.
