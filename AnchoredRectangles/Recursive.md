# Half coverage for recursively decomposable anchor sets

**Theorem.** Take a finite point set in the unit square including the origin. After removing the origin, read the points from left to right and record their relative heights. Suppose this permutation belongs to the class below. For tied coordinates, it suffices that some ordering of the ties on each axis gives such a permutation, keeping the origin first. Then the set admits a packing of interior-disjoint axis-parallel rectangles of total area at least one half. Every point is the lower left corner of a rectangle, possibly of zero area, and no point lies in a rectangle interior.

Start with the empty permutation. Apply any of the following operations finitely often. As usual, each block keeps the relative order of its own heights.

* **Skew sum.** Put two nonempty members next to each other, with every point of the first above every point of the second.

* **Direct sum with a restricted prefix.** Put a nonempty permutation with no decreasing subsequence of length three before any member, with every point of the prefix below every point of the suffix. The suffix may be empty.

* **Direct sum with a decreasing prefix.** Put a nonempty decreasing sequence before any member, again with all prefix points below every suffix point.

In particular, the theorem covers every union of two increasing chains and every direct sum of decreasing blocks. There is no bound on the size, number of descents or number of nested applications of these rules. The class is proper. For example, the permutation (3, 2, 4, 1, 5) does not split by any rule at the first step.

The proof is analytic. We work with distinct coordinates and interior nonorigin points first. The class is closed under taking subsequences and exchanging the axes. This follows from these operations, reversing skew blocks under reflection and dropping any block that becomes empty. A permutation without a decreasing triple is a union of two increasing chains. Indeed its successive record highs form one chain and its other points form a second, since a descent in that second chain would be preceded by a point higher than both. The converse follows by pigeonhole.

## 1. Induction and the first decompositions

Induct on the point count. Affine scaling of the axes gives the same result in every rectangle rooted at one of the points. The origin alone fills the square.

For a skew sum, let x be the least abscissa of the right group and y the least ordinate of the left group. If x ≤ 1/2, pack the bottom rectangle of height y using the origin and the right group by induction. In the top part take horizontal strips based at the left points, each extending to the right edge and stopping at the next higher point or the top. These cover at least (1−x)(1−y), which is at least half the top part. If y ≤ 1/2, reflect. If both exceed 1/2, take the origin rectangle of dimensions x and y together with the horizontal strips. Their total area is at least

```math
xy+(1-x)(1-y)=\tfrac12+2(x-\tfrac12)(y-\tfrac12).
```

### A decreasing prefix

Suppose we have a decreasing prefix followed by a northeast suffix. Its points are precisely the successive record lows. Write (a,b) for its first point and (c,d) for its last. Let A be the largest empty origin rectangle area, D the area outside the union of the northeast quadrants of these records, and m = max(b,c). In particular a,d ≤ A ≤ m.

Vertical strips based at each record and ending at the next record abscissa, with the last strip reaching the right edge, partition the union. The suffix is confined to the last strip. By induction, the origin rectangle and these strips give at least A+(1−D)/2, which suffices if D ≤ 2A. Otherwise we claim

```math
2(D-A)\le m.
```

Indeed, the frontier height at horizontal coordinate x is the minimum height of any record strictly to its left, or one if none. Its product with x is at most A. For x > A the height is at most m, and for x > m it is at most d ≤ A. Consequently

```math
D-A\le\int_A^m\min(m,A/x)\,dx+(1-m)A .
```

If A ≤ m², the right side equals A(2−2m+log(m²/A)). Its unrestricted maximum over positive A is m² exp(1−2m), at most m/2 by 2m ≤ exp(2m−1).

If A ≥ m², the right side is m²+(1−2m)A. For m ≥ 1/2 this is at most 2m²(1−m) ≤ m/2. For m < 1/2 our assumption D > 2A gives A < m²+(1−2m)A, so A < m/2. This again gives the claim.

If m=c, take full vertical strips before the last record and apply induction to the quadrant rooted at that last record. If m=b, reflect. The quadrant retained for induction has area at most 1−m. Thus the total area is at least

```math
A+1-D-(1-m)/2\ge1/2.
```

### A prefix without a decreasing triple

Suppose instead we have a prefix with no decreasing triple followed by a northeast suffix. If the first point (a,b) of the prefix is also lowest, take an origin rectangle of area max(a,b) and half of the northeast box rooted at (a,b) by induction. This suffices because

```math
2\max(a,b)+(1-a)(1-b)\ge1 .
```

Otherwise there are exactly two successive record lows, both in the prefix. The rest of the proof handles this case.

## 2. An estimate for a chain

For an increasing chain beginning at the origin of a normalized box, append the top right corner as an endpoint. Use increments in the two coordinates and define

```math
a_i=x_{i+1}-x_i,\quad b_i=y_{i+1}-y_i,\quad e_i=(1-y_i)a_i-(1-x_i)b_i,
 \qquad S=\sum_i (|e_i|+a_i b_i),\quad J=\sum_i a_i b_i .
```

At each point choose its vertical strip to the top of width aᵢ or its horizontal strip to the right of height bᵢ. The choices are independent. The two candidate areas add to the decrease in the area of the remaining northeast quadrant plus aᵢbᵢ. The better choices therefore give (1+S)/2. Using all vertical or all horizontal strips gives at least (1−S)/2+J. In a general box multiply these bounds and the quantities S and J by the box area.

Both normalized squared gap sums satisfy

```math
\sum_i a_i^2\le S,\qquad \sum_i b_i^2\le S. \tag{1}
```

To prove the second put Bᵢ=1−yᵢ and Cᵢ=(1−xᵢ)/Bᵢ, assigning the appended endpoint the preceding value of C. Then

```math
e_i=(C_i-C_{i+1})B_i B_{i+1},\qquad
 a_i=C_i B_i-C_{i+1}B_{i+1}.
```

Using the initial value C₀=1 and collecting differences gives

```math
\sum_i(b_i-a_i)b_i=\sum_i(C_{i+1}-C_i)
 \left(B_{i+1}b_i-\sum_{k>i} b_k^2\right).
```

The bracket has absolute value at most BᵢBᵢ₊₁, since the sum of squares in it is at most the square of the sum of the remaining gaps. This proves (1) after reflecting for the first inequality.

## 3. Two arms of the staircase

Write the two record lows as (a,b) and (c,d), with a < c, b > d and, by reflection, b ≥ c. Set

```math
A=\max(a,bc,d),\quad L=1-b,\quad W=1-c,\quad D=1-b-c .
```

An origin rectangle of area A is compatible with every packing inside the two northeast quadrants of the records. Partition their union into the left arm P, the lower arm Q and the central box C, also using these letters for the respective areas.

```math
\begin{aligned}
 P&=[a,c]\times[b,1],&\quad |P|&=(c-a)L,\\
 Q&=[c,1]\times[d,b],& |Q|&=W(b-d),\\
 C&=[c,1]\times[b,1],& |C|&=WL.
 \end{aligned}
```

No point other than the origin is outside this union. The suffix lies entirely in C. The points of P increase since a descent there would be followed by (c,d), creating a decreasing triple. Those in Q also increase, since any descent would be preceded by (a,b). In the prefix decomposition into record highs and other points, the P points belong to the first chain and the Q points to the second.

Let S(P) and S(Q) denote the area-scaled bonuses of Section 2 in the two arms. Define

```math
g=1-2A-P-Q-C=aL+bc+dW-2A .
```

Taking the better strips in P and applying induction to the right rectangle rooted at (c,d) suffices if S(P) ≥ g. Reflecting suffices if S(Q) ≥ g. We may therefore assume

```math
S(P)<g,\quad S(Q)<g,\quad 0<g\le bc-A(b+c)\le bcD .
```

In particular D > 0 and A < c. Put

```math
p=\frac{\sqrt{bD}}{L},\quad q=\frac{\sqrt{cD}}{W},\quad Z=\frac{bcD}{WL}.
```

The normalized squared gap sums in P are at most p² by (1), since

```math
\frac{S(P)}{P}<\frac{bc-A(b+c)}{(c-A)L}\le\frac{bD}{L^2} .
```

The middle expression decreases with A and A ≥ bc. The same argument gives q² for Q. Write η for the final normalized height gap in P and ξ for the final normalized width gap in Q. Thus η ≤ p and ξ ≤ q.

We will use

```math
q\le p,\qquad pq\le1/4,\qquad Z\le1/(6\sqrt3)<1/10 .\tag{2}
```

The first follows from b ≥ c. With w equal to the square root of bc, use D ≤ 1−2w and WL=D+w² to obtain

```math
pq=\frac{wD}{D+w^2}\le\frac{w(1-2w)}{(1-w)^2}\le\frac14 ,
```

where the last step is the nonnegativity of (1−3w)². Finally WL ≥ 2√(bcD) and bcD ≤ 1/27 by the arithmetic-geometric mean inequality. This proves (2), in particular q ≤ 1/2.

## 4. A central empty rectangle when p ≤ 4/5

Use coordinates normalized to C. Set u=1−η and v=1−ξ. No point lies inside the rectangle [0,v] × [0,u] there. Indeed every central point from the first chain is above the last P point, while every central point from the second is to the right of the last Q point. The suffix is beyond both.

In P take the horizontal strips except the last, extending each through this empty rectangle to normalized abscissa v. In Q take the better strips except the last. The last point of P roots its remaining terminal rectangle together with [0,v] × [u,1] in C. The last point of Q roots its own remaining terminal rectangle together with [v,1] × [0,1] in C. Each union is a rectangle, and each has a smaller point set, so induction gives half of each. These assignments are compatible because previous strips in the same arm stop at or before the terminal rectangle in at least one coordinate.

Reflect this construction to get a second packing. Its nonfinal vertical strips from Q now fill the same empty central rectangle. The terminal rectangle in Q takes [v,1] × [0,u] and the one in P takes [0,1] × [u,1].

To count the average, each arm contributes once in the better orientation and once in a fixed orientation. Their sum before truncation is at least the arm area plus its J. Each replacement of the last strip by half its terminal rectangle costs half of the last summand of J. Thus the sum still covers at least the arm area. Each packing fills the empty central rectangle. Induction on the two combined terminal boxes credits half of their total area. After counting half of the arm terminals as above, this leaves a credit of half the remaining central area in the global sum. Including the origin, average coverage is at least

```math
A+\tfrac12(P+Q+C)+\tfrac12 Cuv .
```

Here u ≥ 1/5 and v ≥ 1/2, hence uv ≥ 1/10 > Z ≥ g/C. This proves half coverage.

## 5. Vertical strips when p > 4/5

Use the better strips in P. Write x∗ for the abscissa of the last Q point. On [c,x∗] let h(x) be the height of the most recent prefix record high. Extend the last rectangle of P to the right up to the next record high or x∗, whichever comes first. At each subsequent record high before x∗ start a vertical strip to the top, stopping at the next one or x∗. This fills the area above h in that part of C. The function h is nondecreasing, with total increase at most ηL.

Take vertical strips in Q. Extend each nonfinal strip up to h evaluated at its starting abscissa. These extensions are below the upper strips. They contain no central anchor. A nonrecord prefix point in C would have to occur after x∗ because the second chain increases, and the whole suffix also starts after x∗. Unused anchors may take zero rectangles.

Each nonfinal Q width is at most W times the square root of q²−ξ² by (1). The area lost below the upper strips and above the extensions, up to x∗, is at most this maximum width times the total increase of h. Counting everything to the right of x∗ as lost, the fraction lost in C is at most

```math
\xi+\eta\sqrt{q^2-\xi^2}\le q\sqrt{1+p^2}
 =pq\sqrt{1+1/p^2}<\sqrt{41}/16 .
```

Since √41/16 + 1/(6√3) < 1/2, the central coverage exceeds C(1/2+Z). Thus the total exceeds

```math
A+\tfrac12(P+S(P))+\tfrac12(Q-S(Q))+C(1/2+Z)\ge\tfrac12 ,
```

using S(Q) < g ≤ CZ. The induction is complete.

The conclusion also holds for limits of such configurations. Extract a convergent subsequence of all upper right corners. Any strict interior intersection or point in an interior would persist under small perturbations.

*Research note, December 18, 2026. Developed with ChatGPT and Codex. This is an analytic argument. It has not been verified in Lean or peer reviewed. No claim of priority is made.*
