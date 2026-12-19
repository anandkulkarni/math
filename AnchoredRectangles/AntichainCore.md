# Half coverage when the nonminimal points form a chain

**Theorem.** Let the unit square contain finitely many anchors including the origin. Delete the origin, then simultaneously set aside all coordinatewise minimal anchors of the remaining set. If the anchors left after this operation form an increasing chain, there is a lower-left anchored rectangle packing of area at least one half.

The set-aside points form an antichain of arbitrary size. This includes every permutation of nonorigin heights that first decreases and then increases, and permits other interleavings. We work first with distinct interior coordinates apart from the origin. Limits of such inputs are covered by compactness of the upper corners, since an overlap of interiors or a point strictly inside a rectangle persists under small perturbations. Empty rectangles of area zero are allowed.

## 1. An extension estimate for a chain

Consider a chain starting at the origin of a unit square, with the top right corner appended as an endpoint. Write $(x_j,y_j)$ for its vertices and
$$
e_j=(1-y_j)\Delta x_j-(1-x_j)\Delta y_j,\qquad
S=\sum_j(|e_j|+\Delta x_j\Delta y_j).
$$
Choosing at each point either a vertical strip to the top, of width $\Delta x_j$, or a horizontal strip to the right, of height $\Delta y_j$, makes an admissible packing. Taking the larger separately gives $(1+S)/2$ by telescoping the remaining northeast areas. Taking only horizontal strips gives at least $(1-S)/2$.

Let $X_0(y)$ be the nondecreasing step function $x_j$ on $[y_j,y_{j+1})$. Then
$$
X_0(y)\ge y-\sqrt S .
$$
Indeed, let $Z$ be the linear interpolation of x as a function of y. The derivative of $(1-Z(y))/(1-y)$ has absolute value $|e_j|/((1-y)^2\Delta y_j)$ on each open segment. Its value before differentiation at zero is one. Integrating first over the derivative and then over y gives $\int_0^1|Z(y)-y|\,dy\le\sum_j |e_j|/2$. Since $\int_0^1(Z-X_0)=\sum_j \Delta x_j\Delta y_j/2$, the integral of $|X_0(y)-y|$ is at most $S/2$. Monotonicity makes it at least $(y-X_0(y))_+^2/2$ for each y.

Suppose an adjacent strip entering the square from the left at height y can be extended to abscissa $X_0(y)$ and reaches the top. Under the horizontal choice this adds $(1-y)X_0(y)$ without obstruction. Taking the better of the original packing and this alternative gives, including the extension, at least
$$\frac{1+f(y)}2,\qquad
f(y)=s(y)^2,\qquad s(y)=\frac{\sqrt{(1-y)(1+3y)}-(1-y)}2.$$
Indeed $s(y)^2=(1-y)(y-s(y))$ and
$\max\{S,-S+2(1-y)(y-\sqrt S)\}\ge s(y)^2$,
using the first entry if $\sqrt S\ge s(y)$ and the second otherwise. These estimates transfer to any rectangle by scaling, and to an upward extension by exchanging axes.

## 2. Filling the staircase around the chain

The nonorigin minimal anchors are successive records $(x_i,h_i)$, with x increasing and heights decreasing. Write $U$ for the union of their northeast quadrants inside the square, $D=1-|U|$, and A for the largest area of an empty rectangle rooted at the origin. This rectangle can always be added to any packing inside U. A frontier height $Y(x)$, equal to the lowest anchor height strictly left of x or one if none, satisfies $xY(x)\le A$. In particular $D\le A+A\log(1/A)$. If there is no chain left, vertical strips from the records fill U, giving area at least $1-1/e>1/2$. The singleton input is immediate.

Otherwise let $(t,u)$ be the first point of the remaining chain. All its points are in the box $K=[t,1]\times[u,1]$. The records dominated by $(t,u)$, meaning those weakly southwest of it, form a nonempty consecutive block. Put
$$
z=\max x_i,\qquad v=\max h_i
$$
over this block. Let H be the height of the preceding record or one if absent, and X the abscissa of the following record or one if absent. Then $z<t<X$ and $v<u<H$.

All records before the block have height above u. They can fill their entire region to the left of K and above H, using vertical strips to the top ending at the next record or t, or horizontal strips ending at t. The records after the block do the same in the region below K and to the right of X, by reflection. The remaining portion of $U\setminus K$ is the staircase of the block inside $[0,X]\times[0,H]$, with the corner $[t,X]\times[u,H]$ removed.

To fill this portion choose a distinguished record $(x_i,h_i)$ in the block. Use vertical strips to H for earlier block records ending at the following record, and horizontal strips to X for later ones ending at the preceding height. The distinguished record is left with a rectangle missing its upper right corner. If it is the first block record, take its full height up to H with right edge t. If it is the last, take its full width to X with top u. The better construction leaves area
$$L=\min\{(u-v)(X-t),\ (t-z)(H-u)\}.$$

The packing in K contributes half its area or more. For any earlier record of height h above u we can use the alternative of Section 1 with $y=(h-u)/(1-u)$. Use vertical strips for the records before this one, its own rectangle from height h to the top and rightwards past t as far as the chain allows, and horizontal strips ending at t for the remaining records above u, all below h. This retains full coverage of the earlier region. Similarly any record to the right of the block at abscissa x gives an upward extension using $(x-t)/(1-t)$. Consequently the total area is at least
$$
 A+1-D-L-\tfrac12(1-t)(1-u)(1-b),
$$
where b is the maximum of zero and all the values $f((h-u)/(1-u))$ and $f((x-t)/(1-t))$ just described.

## 3. Moving the reference corner to $(z,v)$

Define $s^2$ as the maximum of zero and all the corresponding values with reference corner $(z,v)$, namely $f((h-v)/(1-v))$ and $f((x-z)/(1-z))$. We claim
$$
2L+(1-t)(1-u)(1-b)\le(1-z)(1-v)(1-s^2). \tag{1}
$$
Fix a record giving the maximum on the left side of the chain, and use
$$
a=\frac{u-v}{1-v},\qquad c=\frac{t-z}{1-z},\qquad r=\frac{h-v}{1-v},\qquad q=\frac{r-a}{1-a}.
$$
Since $h\ge H$, the normalized loss $L/((1-z)(1-v))$ is at most $\min\{c(r-a),a(1-c)\}$. Also $b\ge f(q)$. It suffices to show
$$
a+c-ac-2\min\{c(r-a),a(1-c)\}+(1-a)(1-c)f(q)\ge f(r).
$$
The minimum over c occurs at zero, one or $a/r$. At one the assertion follows from $f(r)\le1$. At zero it follows because $(1-f(y))/(1-y)$ is increasing. Indeed $f'(y)=2s(y)(1-2y+s(y))/(2s(y)+1-y)\le1-y$, using $s(y)\le y$, and $f(y)\le y$.

At $c=a/r$ it is enough, putting $g(y)=y f(y)$, that
$$g(r)\le a(1-r+a)+(1-a)^2g(q).$$
This follows from the decreasing function
$$\frac{w-g(1-w)}{w^2}=2-w+(1-w)s(1-w)/w,$$
since $s(1-w)/w=(\sqrt{4/w-3}-1)/2$ and $1-r=(1-a)(1-q)$. In fact this gives the stronger first term $a(1-r)$. This proves (1) if the maximum comes from the left, and the other case is its reflection. If no record exists on either side, the same argument uses $r=1$ and $f(1)=0$.

It remains to prove
$$
D-A\le \tfrac12\{z+v-zv+(1-z)(1-v)s^2\}. \tag{2}
$$
If $A\le zv$, the right side is at least $\sqrt A-A/2$, which is at least $A\log(1/A)$. To see the latter put $w=1/\sqrt A$ and minimize $w-1/2-2\log w$ at 2. Thus assume $A\ge zv$.

## 4. The frontier has a gap in each direction

First, $0\le s\le1/3$ since $s(y)^2=(1-y)(y-s(y))\le (1-s(y))^2/4$. Put
$$
r_\pm=\frac{1+s\pm\sqrt{1-2s-3s^2}}{2}.
$$
Every record height above v has normalized value $(h-v)/(1-v)$ outside $(r_-,r_+)$, by the definition of s and the equation for $s(y)$. Likewise no record abscissa above z has normalized value in that interval.

Define $l(w)=w+(1-w)r_-$ and $h(w)=w+(1-w)r_+$. For fixed w, let $m(q,w)$ be the integral on $0<x<1$ of $\min(1,q/x)$ rounded down to $l(w)$ whenever it is strictly between $l(w)$ and $h(w)$. With $l=l(w)$ and $h=h(w)$, integration gives
$$
m(q,w)=\begin{cases}
q(1-\log q)-q[\log(h/l)-1+l/h],&0<q\le l,\\
q(1-\log h)+l(1-q/h),&l\le q\le h,\\
q(1-\log q),&h\le q\le1,\\
1,&q\ge1 .
\end{cases}
$$

Since $(z,v)$ lies in U, the region of area D is contained in the union of the strip $x\le z$ and the strip $y\le v$. In the first strip the frontier height is bounded by $\min(1,A/x)$ with the indicated forbidden gap for w equal to v. The reflected statement holds in the second strip. Both upper envelopes contain the full rectangle $[0,z]\times[0,v]$ because $A\ge zv$. Hence
$$D\le z\,m(A/z,v)+v\,m(A/v,z)-zv.$$
For (2) it is enough to prove
$$
z\,m(A/z,v)+v\,m(A/v,z)-A
\le\tfrac12\{z+v+zv+(1-z)(1-v)s^2\} . \tag{3}
$$

## 5. Reducing the estimate to equal arguments

For $s\ge2/7$ the elementary inequality
$$ t+\frac{4(1-t)^2}{49t}\ge\frac37\qquad(0<t<1) \tag{4}$$
follows from $53t^2-29t+4>0$. Dropping the forbidden gaps, use $m(q,w)\le q(1-\log q)$ for $q\le1$. If both $z,v\ge A$, put $t=\sqrt{zv}$. The left side of (3) is at most $A[1+2\log(t/A)]\le2t e^{-1/2}$ and the right side at least $t+t^2/2+(1-t)^2s^2/2$. This suffices by (4) and $e^{-1/2}<17/28$, which follows by summing the degree-four exponential series at $1/2$.

We first dispose of $z<A$ or $v<A$ for all s. If both are at most A, the left side of (3) is at most $(z+v)/2$. Suppose $z<A\le v$, the reflected case being identical. Ignoring the gap, the excess of the left over the right side is at most
$$ A\log(v/A)+\tfrac12 A(1-v)-v/2\le v(e^{-(1+v)/2}-1/2).$$
This is nonpositive if $v\ge2/5$, since $e^{7/10}>2$. If $v<2/5$, the excess can only increase on replacing z by A. Indeed the first term on the left is z. In $m(A/v,z)$ raising z increases the lower endpoint of the forbidden gap, which cannot decrease the integrand. Raising the upper endpoint h has derivative at worst $-1$ by the displayed formulas for m. Therefore the derivative in z of the left side is at least $1-v$, while that of the right side is at most $(1+v)/2$. For $v$ between $1/3$ and $2/5$ use the sharper bound $1-v(1-r_+)$ on the first derivative, which exceeds $(1+v)/2$ since $r_+\ge2/3$. This reduces to $z,v\ge A$ and justifies the preceding argument for $s\ge2/7$.

Now $s\le2/7$, so $r_-\le3/7$, $r_+\ge6/7$. Fix $zv$ and A and put $\lambda=A/(zv)$, $c_0=(1-s^2)/2$. Define
$$
J(w)=\frac{m(\lambda w,w)-c_0}{\lambda w}.
$$
For $0<\lambda w\le1$ this function is concave in $\log w$. To verify this use the derivative operator $E=w\,d/dw$. The term $-c_0/(\lambda w)$ contributes $-c_0/(\lambda w)$ to $E^2J$. On the branch $\lambda w\ge h(w)$ every other term is affine in $\log w$. On the branch $\lambda w\le l(w)$ the nonaffine terms remaining are $-\log h+\log l-l/h$. The first and last are concave, since $E^2(l/h)\ge0$ for $r_+\ge1/2$ and $w\le1$. The middle contributes at most $1/4$ to $E^2J$, less than $c_0$. On the middle branch the nonconstant terms of J are
$$-\log h-l/h+(r_--c_0)/(\lambda w),$$
all concave. At $\lambda w=l$ the derivatives agree. At $\lambda w=h$ the derivative can only jump down, since the correction vanishes there from below with nonnegative slope as w increases. The ratios $\lambda w/l$ and $\lambda w/h$ are nondecreasing. This proves the concavity claim, including by continuity at endpoint parameters.

In (3) subtract $c_0(z+v)$ from both sides. The variable terms on the left are now $A[J(z)+J(v)]$ and the right side depends only on the product. Concavity therefore reduces the proof to $z=v=t$.

## 6. The scalar inequality

Write $q=A/t$, $l=l(t)$ and $h=h(t)$. We require
$$
m(q,t)-q/2\le 1/2+t/4+s^2(1-t)^2/(4t).
$$
On $h\le q\le1$ the left side is decreasing since $h\ge6/7$, and on $[l,h]$ it is affine. On $0<q\le l$ it is bounded above by the unrestricted maximum of the formula on this branch. Thus it suffices to check the two bounds
$$h(1/2-\log h),\qquad u e^{1/2-u},\quad u=l/h.$$

The first is at most $1/2+(1-h)/2$, by $-h\log h\le1-h$. Since $(1-r_+)(1-r_-)=s^2$, we have $(1-h)/2\le7s^2/8$. This is at most $t/4+s^2(1-t)^2/(4t)$, whose minimum is $(s\sqrt{1+s^2}-s^2)/2$ for $s>0$, using $s\le2/7$.

For the second bound, $u e^{1-u}\le1-(1-u)^2/2$ by the exponential series. Since $3/5<e^{-1/2}<17/28$, and $1-u\ge(1-t)\sqrt{1-2s-3s^2}$, it suffices that
$$
t+(1-t)^2\left[s^2/t+\tfrac65(1-2s-3s^2)\right]\ge3/7.
$$
This is immediate for $t\ge3/7$. For $t\le1/4$ the bracket is bounded below by $4s^2+\tfrac65(1-2s-3s^2)\ge1/2$ on $[0,2/7]$, so the sum is at least one half. For $1/4\le t\le3/7$ the bracket is bounded below by $\tfrac73s^2+\tfrac65(1-2s-3s^2)\ge2/5$, so the sum is at least $1/4+(2/5)(3/4)^2>3/7$.

This proves (3), hence (2). Together with (1) and the construction in Section 2 this yields a packing covering at least half the square.

