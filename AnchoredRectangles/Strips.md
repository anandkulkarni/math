# Why the two strip partitions stop short of half

For a finite set of points of the unit square containing the origin, take the coordinatewise minimal points after removing the origin. Their northeast quadrants form a staircase. Two natural constructions use a largest empty origin rectangle and partition that staircase into vertical strips or horizontal strips, each rooted at one of its minima. Within each strip one may solve the entire anchored packing problem optimally.

**Proposition.** There are 55 anchors for which both of these constructions cover less than 49.61%, yet a different valid packing covers more than 59.76%. In a sequence of instances the two strip constructions tend to the first fraction below, while the actual optimal area tends to the second.

```math
\frac{1-e^{-2}}{2}=0.432332\ldots,\qquad 1-2e^{-2}=0.729329\ldots .
```

This distinction matters for attempts to prove Freedman's half-area conjecture by induction. Even exact solutions of the strip subproblems leave a gap.

## 1. Put one anchor at each diagonal intersection

Fix an integer m ≥ 2 and a ratio q > 1. Define

```math
x_i=q^{i-m-1}\quad(1\le i\le m+1),\qquad h_j=q^{-j}\quad(0\le j\le m),
 \qquad d_i=x_{i+1}-x_i,\quad e_j=h_{j-1}-h_j .
```

Use the records (xᵢ,hᵢ) and the two strip systems

```math
V_i=[x_i,x_{i+1}]\times[h_i,1],\qquad W_j=[x_j,1]\times[h_j,h_{j-1}].
```

For 1 ≤ j ≤ i ≤ m take the intersection of the rising diagonals of Vᵢ and Wⱼ. Denote it by (Pᵢⱼ,Qᵢⱼ). Omit (i,j)=(m,1), where the intersection is (1,1). Include the origin. The diagonal points with i=j are the records.

The intersection lies in the cell of width dᵢ and height eⱼ. Indeed at the left edge of the cell the V diagonal is at the record height, at or below the W diagonal. At the right edge it is at height one, at or above that diagonal. The V slope is strictly larger since dᵢ ≤ 1−xⱼ and eⱼ ≤ 1−hᵢ, with at least one strict inequality. The only equalities at the cell edges are the records and the omitted point. Thus all nonrecord intersections are interior to their cells. There are m(m+1)/2 points including the origin.

For exact calculation write

```math
P_{ij}=x_i+d_i u_{ij}=x_j+(1-x_j)v_{ij},\qquad
 Q_{ij}=h_i+(1-h_i)u_{ij}=h_j+e_j v_{ij}.
```

These are two linear equations in two unknowns.

## 2. Exact coverage within each strip

The largest empty origin rectangle has area A=q⁻ᵐ, since each staircase corner gives xᵢhᵢ₋₁=A and the final corner gives hₘ=A. The remaining rectangles are confined to the union of the record quadrants, of area

```math
B=\sum_i d_i(1-h_i)=1-A-m(1-1/q)A .
```

In any vertical strip, all anchors lie on its rising diagonal. Normalize this strip to a unit square and let the normalized diagonal coordinates be t₀=0 < t₁ < ⋯, appending 1. At each anchor at least one side of its rectangle has length at most the next gap. Vertical strips attain all the resulting individual area bounds simultaneously. The optimal fraction is

```math
\sum_\ell (1-t_\ell)(t_{\ell+1}-t_\ell)
 =\frac12\left(1+\sum_\ell(t_{\ell+1}-t_\ell)^2\right).
```

Reflection gives identical total area for the horizontal partition.

Choose q=exp(2/m). The largest gap in Vᵢ is at most 2e₁/(1−hᵢ), because there is one point in each successive row except the omitted top corner. The sum of squares is at most this largest gap. Thus the total strip packing has area between A+B/2 and A+B/2+e₁. As m tends to infinity, A=e⁻², e₁ tends to zero and B tends to 1−3e⁻². This proves the first limit.

## 3. An alternative packing across the strip boundaries

Keep the origin rectangle. At (Pᵢⱼ,Qᵢⱼ) choose width and height

```math
\min(d_i,P_{i+1,j+1}-P_{ij}),\qquad
 \min(e_j,Q_{i,j-1}-Q_{ij}),
```

respectively, substituting coordinate 1 for a missing neighbor.

In a single column the height constraint separates the rectangles. Two columns apart, separation in the horizontal direction follows because the column widths increase. Likewise two rows apart there is vertical separation because the row heights increase upward. In adjacent columns, a competing point in the right column that is at most one row away starts no farther left than the point in row j+1 of that column. This follows from the rising diagonal within the right column. The width constraint gives separation. The origin rectangle is disjoint from the record quadrants in interior. All rectangles at the other points have positive area, so their interior disjointness also excludes anchors from interiors.

Here is a direct estimate of the lost area compared with B. For i < m, the fractional width loss is at most

```math
(u_{ij}-q u_{i+1,j+1})_+\le\frac{2e_1}{1-h_i}.
```

Indeed the vertical coordinate drops by at most two row heights, and replacing the base height hᵢ by the smaller hᵢ₊₁ only increases the normalized coordinate of a fixed height. Similarly for j > 1 the fractional height loss is at most

```math
(v_{ij}-q v_{i,j-1})_+\le\frac{d_i}{1-x_j}.
```

Both points are in the same column, and the new base abscissa is smaller. Multiply these losses by the cell areas dᵢeⱼ and sum. Using the sums of the row heights in a column and of the column widths in a row bounds the two losses by 2e₁ and dₘ respectively. Allow the entire last column and first row, including the omitted cell, as additional loss of at most dₘ+e₁. The resulting packing tends to A+B, which is an upper bound for any packing. This gives the second limit.

## 4. A finite witness

Use m=10 and q=6/5. The origin area is (5/6)¹⁰. The table records integer bounds at scale 10⁸. For each column the second entry rounds the exact strip optimum up and the third rounds the area of the constructed rectangles with anchors in that column down.

| Column | Strip upper bound | Alternative lower bound |
| --- | ---: | ---: |
| Origin | 16150559 | 16150558 |
| 1 | 538352 | 538351 |
| 2 | 888456 | 1064604 |
| 3 | 1308460 | 1752628 |
| 4 | 1812198 | 2587544 |
| 5 | 2416660 | 3578585 |
| 6 | 3142757 | 4740608 |
| 7 | 4016568 | 6089067 |
| 8 | 5071301 | 7632868 |
| 9 | 6350440 | 9354615 |
| 10 | 7913145 | 6273262 |
| Total | 49608896 | 59762690 |

All entries follow from the displayed linear equations and area formulas using rational arithmetic. I also checked every pair of constructed rectangles for interior overlap and tested every input point against every rectangle interior with exact fractions.

*Research note, December 18, 2026. Developed with ChatGPT and Codex. No Lean verification, peer review or priority claim is implied.*
