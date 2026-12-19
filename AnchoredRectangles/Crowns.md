# A 40.204% guarantee for anchored rectangles

**Theorem.** Given any finite set of points in the unit square including the origin, place one axis-parallel rectangle at each point with that point as lower left corner. The rectangles can be chosen with pairwise disjoint interiors containing no input points, and with total area at least

```math
\frac{b-1/2+0.07728}{1+1/R+b\log R}>0.40204,\qquad
 R=\frac{27}{5},\quad b=\frac{R+1/R}{2}.
```

Zero areas are allowed. In general position the algorithm TilePacking attains this guarantee.

The proof develops the crown method of C. Damerius, D. Kaaser, P. Kling and F. Schneider, [On Greedily Packing Anchored Rectangles](https://arxiv.org/abs/2102.08181), ICALP 2021, who established a 39 percent guarantee. The change here is to discount the charge on two fixed triangles near the outer corners of the region containing the crowns. Moving each staircase corner along a diagonal makes the weighted local inequality reducible to a single step on a hyperbola. The proof uses only elementary inequalities and calculus. All decimals in inequalities are exact rationals.

## 1. Staircases and towers

Assume for now that the nonorigin points are interior, with all abscissas, all ordinates and all coordinate sums distinct. Process points in decreasing order of coordinate sum. At p take the closed northeast quadrant in the square and keep the closure of the interior remaining after deleting all earlier quadrants. These tiles partition the square up to boundaries since the origin is present. Each tile is a staircase. Write its upper corners relative to p as (xᵢ,yᵢ) in order of strictly increasing positive xᵢ and strictly decreasing positive yᵢ, for 1≤i≤m. Set x₀=0. Its area B and largest anchored rectangle area A are

```math
B=\sum_{i=1}^m(x_i-x_{i-1})y_i,\qquad A=\max_i x_i y_i .
```

These rectangles constitute a valid packing. Every earlier point is excluded from the interior by its quadrant and every later point has smaller coordinate sum than the anchor.

Use s=x+y, d=x−y, so area is ds dd/2. Two consecutive corners (x,y),(X,Y) define a tower

```math
s(p)\le s\le s(p)+H,\quad d(p)+l\le d\le d(p)+r,
 \qquad H=x+Y,\quad l=x-y,\quad r=X-Y .
```

The inner corner a=p+(x,Y) is an earlier input point. Indeed the boundary drops at abscissa pₓ+x precisely because a newly encountered earlier quadrant starts at height pᵧ+Y. In particular the tower's top level is s(a). The whole tower belongs to

```math
\mathcal D=\{(s,d)\mid |d|\le1,\ 0\le s\le 2-|d|\} .
```

At each end of its d interval the corresponding staircase corner lies in the square and has level at least s(a). Concavity gives the claim between the ends.

Towers have disjoint interiors. This is immediate within one tile. If towers from two different tiles overlap vertically in their interiors, their inner corners are processed before both bases. Such an earlier point cannot be strictly southwest of either tile's upper corners, since its open northeast quadrant misses the closure of the remaining region. The two inner corners must be distinct, since if they coincided the earlier base would be strictly southwest of an upper corner of the later tile. For the same reason the inner corners cannot be comparable, since distinct input points cannot share a coordinate. Write them as (u,v),(U,V) in global coordinates with u < U, v > V. The first tower's right corner (b,v) has b≤U and the second tower's left corner (U,c) has c≤v. Hence b−v≤U−c, separating their d intervals.

## 2. The two triangles

Put k=0.184 and θ=0.84, so θ k=0.15456. Give the subset

```math
\mathcal T=\{(s,d)\in\mathcal D\mid |d|\ge 1-k+ks\}
```

weight 1−θ, and the rest of 𝒟 weight one. Its two triangles have total area k/2 in the original units, by integrating k(1−s) over 0≤s≤1. Thus the weighted area of 𝒟 is 3/2−0.07728.

For each tile translate its anchor to the origin. Denote the available width and height by M=1−pₓ, N=1−pᵧ, and use local coordinates S=s−s(p), D=d−d(p). Enlarge the discounted region for its towers to

```math
D\ge (1-k)M+kS\quad\text{or}\quad -D\ge(1-k)N+kS. \tag{1}
```

Indeed, the exact right threshold in local coordinates contains the extra nonnegative summand (1+k)pᵧ, and the left one contains (1+k)pₓ. Let C be the resulting weighted area of this tile's towers, called its charge. By disjointness,

```math
\sum_{\mathrm{tiles}}C\le 3/2-0.07728 .\tag{2}
```

Put α=1+b, L=log R, and δ=bL−(R−1/R)/2. We will show that every tile satisfies

```math
\alpha B-C\le(\alpha+\delta)A .\tag{3}
```

As the tiles have total area one and α+δ=1+1/R+bL, summation proves the claimed guarantee.

## 3. Moving the corners

Scale all lengths, including M,N, by 1/√A, retaining the same letters. Condition (1) scales with the box. We now prove α B−C≤α+δ for abstract staircases with xᵢ≤M, yᵢ≤N, and xᵢ yᵢ≤1. The box dimensions stay fixed throughout the argument.

Take a corner with xᵢ yᵢ < 1. Move it by (t,t) in both directions while the weak coordinate order, nonnegativity, box limits and product bound hold. The area B has second derivative 2. The two neighboring towers, when present, have fixed horizontal intervals in D and heights of slope one. For each, the derivative of its charge with respect to height is half the weighted length at the top. As the height increases, the two thresholds in (1) move apart at speed 2k. Thus each charge has second derivative at most θ k wherever defined, with continuous first derivative. The objective α B−C is convex on the feasible interval. At one of its endpoints it is at least as large.

If two abscissas coincide, delete the lower of the two corners. The outgoing tower from the deleted corner, if present, now extends over the lost interval at no greater height than the removed tower. Charges cannot increase, since their weight is positive and depends only on location in this fixed box. The area is unchanged. Reflect for equal ordinates. A first corner with zero abscissa or last corner with zero ordinate may also be discarded.

Apart from hitting the hyperbola or deleting a corner, the only possible stop is a box side. Consider xₘ=M and vary yₘ alone, reflecting for y₁=N. The one-corner case is immediate, so assume m≥2. Write l=xₘ₋₁−yₘ₋₁, r=M−yₘ, H=xₘ₋₁+yₘ. If r≤−(1−k)N then yₘ≥(1−k)N, so B≤MN≤1/(1−k) and α B < α+δ. We can thus restrict to r≥−(1−k)N.

Use a₊=max(a,0) and

```math
J(a,H)=\frac{a_+^2-(a-kH)_+^2}{4k},\qquad c=(1-k)M,\quad c'=(1-k)N .
```

Integrating over height shows that the area of the last tower in (1) is

```math
J(r-c,H)-J(l-c,H)+J(-l-c',H)-J(-r-c',H) .
```

The last term vanishes. The second derivatives of the first three signed terms with respect to yₘ are at least −1−k/2,0,−k/2, respectively. For the first, the negative square can be active only when the positive one is active, yielding (1−(1+k)²)/(2k). For the others only H varies. Since the unweighted tower area H(r−l)/2 has second derivative −1 and B is affine, the objective has second derivative at least

```math
1-\theta(1+k)=0.00544 .
```

It is continuously differentiable and piecewise quadratic. Thus an endpoint suffices again.

In each step we either obtain the bound directly, delete a corner, or put a previously unsaturated corner on xy=1. The side argument is applied immediately if needed. This proves the reduction in finitely many moves.

## 4. A single step

For consecutive corners (x,1/x),(X,1/X) put

```math
u=\log x,\qquad v=\log X,\qquad w=xX,\qquad z=X/x,\qquad h=z-1,\qquad K=1+(w+1/w)/2 .
```

The first column has area 1. This step adds h/z to B and has tower area Kh/z, because H=x+1/X, H²/2=K/z and r−l=hH. Write its area in (1) as KF/z, so 0≤F≤h. It suffices to prove

```math
zI\ \ge\ h(\alpha-K)+\theta KF,\qquad
 I=\int_u^v(b-\cosh(2t))_+\,dt . \tag{4}
```

Indeed, after division by z the right side is this step's contribution to α B−C. The integral over the entire real line is bL−sinh L=δ, giving (3). We can take w≥1 by reflecting the whole staircase in the diagonal when analyzing this step.

For a∈ℝ define

```math
\Psi_h(a)=\int_0^h \min\{1,(a-j)_+/k\}\,dj .
```

At the right end of the tower the amount by which D exceeds (1−k)M, divided by H, is at most (kX−1/X)/H, since M≥X. Moving left by jH reduces this by j. The corresponding portion of the height in (1) is bounded by the integrand above. Reflecting at the left end and using N≥1/x gives

```math
F\le\Psi_h\left(\frac{kwz-1}{w+1}\right)+\Psi_h\left(\frac{kz-w}{w+1}\right) .\tag{5}
```

In particular Ψₕ(a)≤min(a₊,a₊²/(2k)).

### 4.1. Steps inside or across the support

When wz≤R, both endpoints are inside the support in (4) and F=0 since kR < 1. Integration gives

```math
zI-h(\alpha-K)=b(z\log z-z+1)-(w+1/w)h^2/4 .
```

Here z log z−z+1=h²∫₀¹(1−t)/(1+ht) dt≥3h²/(2(z+2)) by Jensen's inequality. Also w+1/w≤R/z+z/R since 1≤w≤R/z. We need (z+2)(R/z+z/R)≤6b on [1,R]. The left side is convex and the endpoint values suffice.

When z≥Rw, the whole support lies between the endpoints and I=δ. In (5) the two arguments, if nonnegative, sum to kz−1≤kh. If only the first is positive, it is at most kh since k(w+1−z)≤1. Thus F≤kh and

```math
h(\alpha-K)+\theta KF\le h(b-1+2\theta k)\le h\delta .
```

The last inequality uses δ > 2.1020.

### 4.2. Steps beyond the support

Suppose w/z > R. Then I=0 and only the first term of (5) can contribute. If w≥50 use (1−θ)K≥α. Otherwise R < w < 50 and 0 < h < h₀=(w−R)/R. Dividing (5) by h and dropping the cap gives

```math
F/h\le \int_0^1\left(\frac{w-1/k}{w+1}+h\left(\frac w{w+1}-\frac{t}{k}\right)\right)_+dt .
```

The right side is convex in h. It suffices to show that at zero and h₀ it is at most

```math
(K-\alpha)/(\theta K)=\frac{(w-R)(w-1/R)}{\theta(w+1)^2} .
```

At zero this follows since the quadratic

```math
(w-R)(w-1/R)-\theta(w+1)(w-1/k)
```

has positive leading coefficient and discriminant less than −0.10. At h₀, use 1/k≥R to bound the integrand by h₀((w+R)/(w+1)−t/k)₊. Its integral is at most kh₀(w+R)²/(2(w+1)²). The required inequality follows from

```math
\theta k(w+R)^2\le 2R(w-1/R)
```

on [R,50], by checking both endpoints and using convexity.

### 4.3. Steps crossing one endpoint

It remains that wz≥R, w/z≤R and z≤Rw. The left contribution in (5) vanishes. Set

```math
t=\sqrt{Rz/w},\quad a=\sqrt{wz/R},\qquad 1\le t\le R,\quad a\ge1 .
```

Then z=ta, w=Ra/t and

```math
I=b\log t-\tfrac14(R-1/R-R/t^2+t^2/R).
```

As the first argument in (5) is at most k(wz−R)/(w+1), the two bounds on Ψₕ show, after multiplying (4) by 4wt², that it suffices to prove

```math
\begin{aligned}
 U&=4R t^2a^2 I +(ta-1)(2R^2a^2+2t^2-4bRta)\\
 &\ge \min\{\gamma Rt^2(a^2-1)^2,\ 2\gamma t(a^2-1)(Ra+t)\}.
\end{aligned}\tag{6}
```

Here γ=0.85 rounds θ kR up.

## 5. Proof of the last inequality

Write d=t−1, s=a−1, P=2d³/t and m=γ R/2=2.295. First,

```math
B_0(t)=4Rt^2 I-2d^2(R^2-t)\ge4d^3 . \tag{7}
```

Indeed F₀(t)=B₀(t)−4(t−1)³ and its first two derivatives vanish at one. Differentiating four times gives

```math
F_0^{(4)}(t)=-4(R^2+1)/t^2-24<0 .
```

By the integral remainder formula,

```math
\frac{F_0(1+d)}{d^3}=\tfrac12\int_0^1(1-x)^2 F_0'''(1+dx)\,dx
```

is decreasing for d > 0. At t=R we have I=δ and F₀(R) > 63. This proves (7).

Using 2R²a²+2t²−4bRta=2(R²a−t)(a−t), expansion now gives

```math
\frac{U}{2t}\ge P(1+s)^2-d^2s+(R^2-t^2+t-1)s^2+R^2s^3 .\tag{8}
```

**Case 0≤s≤1.** Subtract the first candidate in (6) divided by 2t, namely mt s²(2+s)². Using s⁴≤s³ leaves the lower bound

```math
P+(2P-d^2)s+(P+R^2-t^2+t-1-4mt)s^2+(R^2-5mt)s^3 .
```

If 1≤t≤2, the cubic coefficient is positive and the quadratic one exceeds 7. Thus the expression is at least P−d²s+7s²≥P−d⁴/28≥0.

If 2≤t≤R, then P≥d² and P+(2P−d²)s≥(3P−d²)s². Factoring out s² leaves an affine expression in s. Using −8/t≥−4, its endpoint values are bounded below respectively by

```math
6t^2-(21+4m)t+18+R^2,\qquad
 6t^2-(21+9m)t+18+2R^2 .
```

Both have negative discriminant and positive leading coefficient.

**Case s≥1.** Subtract the second candidate in (6) divided by 2t, namely γ s(2+s)(R(1+s)+t). The quadratic coefficient in the difference is

```math
P+R^2-t^2+t-1-\gamma(3R+t)
 \ \ge\ R^2-R-1-4\gamma R>0 ,
```

since P≥d²−1. The linear coefficient is at least −1−4γ R, using d²≤1 for t≤2 and P≥d² otherwise. It is covered by the cubic coefficient R²−γ R > 1+4γ R because s≥1. The constant term is nonnegative. This finishes (6), hence (4) and (3).

## 6. Numerical checks and ties

For clarity, 1.686398 < log(27/5) < 1.686400. These bounds follow by summing 2v²ʲ⁺¹/(2j+1) over j from 0 through 19 with v=11/16 and bounding the remainder by 2v⁴¹/(41(1−v²)). They give δ > 2.1020 and the stated bound, whose value is approximately 0.40204058.

For nongeneric inputs, approximate by generic ones keeping the origin fixed. Take a convergent subsequence of the lists of upper right corners. Any point strictly inside a limiting rectangle, or any overlap of two interiors, would persist under small perturbation. The limiting packing therefore works, and areas converge.

This proves the guarantee for every finite set. The half-area conjecture remains unresolved by this argument. Damerius et al. exhibit examples on which TilePacking covers less than 43.3 percent, so an analysis of this algorithm alone cannot establish half.

*Research note, December 18, 2026. Developed with ChatGPT and Codex. The proof has undergone AI checks, without Lean verification or peer review. No priority claim is made.*
