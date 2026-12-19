# The sharp anchored packing bound through twelve points

**Theorem.** For $1\le n\le12$ points in the unit square, including the origin, the minimum possible optimal lower-left anchored rectangle packing area is $f_n=(n+1)/(2n)$. Only the equally spaced diagonal attains this value.

This note uses the geometric setup, rounding lemma and integer shortest-path method in *TwoDirections.md*. The attached *SharpTwelve.cpp* verifies all finite inequalities here independently of any larger-size results. The proof is computer-assisted. The original sharp conjecture is Vincent Bian's [Conjecture 2](https://arxiv.org/abs/1809.01769).

Work with distinct interior coordinates away from the origin and take limits as in the companion note. Write $N=n-1$, let $m$ count record lows after the origin, and use $A$ for the largest empty rectangle area at the origin. Induct on $n$, retaining a second guarantee $G_n$ for inputs with $m\ge2$ in general position. The one-strip case follows exactly from $A+f_N(1-A)^2\ge f_n$. The first two sizes need only this and the trivial base case. The upper example is the equally spaced diagonal.

## 1. The basic estimate with a minimum number of strips

Use the average of the two strip bounds, with exact child coefficients $f_j$. If there are at least $r$ strips, each count is at most $n-r$. We call the unstrengthened estimate for $r=2$ the basic estimate. It also applies to relaxed pairs of positive count lists separately summing to $N$, regardless of whether real point sets realize them.

For clarity the following are details of the reduction to equality when requiring a minimum number of strips. After clipping, if any two record abscissae coincide, merge them, keeping the lower height. Assign the **maximum** of the two counts in each direction. The lost vertical box had zero width and the horizontal boxes had equal widths. Each new coefficient is at most either original coefficient. Both count totals drop by at least one. Equal heights permit the symmetric operation. The remaining counts may be increased to any desired common budget at least as large as the two new totals, only weakening the estimate. Therefore a collapse from two or more strips to one costs at least $f_{n-1}$ by one-strip induction. A collapse to a shorter list still containing two or more strips is bounded below by the basic estimate for $n-1$ with budget $N-1$.

If no such collapse is used, the endpoint reduction of the companion note gives $x_{i+1}h_i=A$. Indeed at fixed A, minimize over the compact coordinate domain and discrete count choices. Each interior record abscissa can move to an endpoint of its admissible interval without raising the objective. If coincidences are excluded, that endpoint must satisfy the product equality, including the endpoint 1 since the associated height is at least A. These moves may be made in succession since the heights remain fixed. For the basic estimate an equivalent way to handle any merge retaining at least two records is to restore the full budget $N$ and choose a minimizer of least length. This leaves only the collapse to one strip as a separate case.

For $n\le9$ the basic estimate suffices for the sharp bound, but sharper multi-strip bounds at smaller sizes improve later calculations. For $4\le n\le 12$ verify the unstrengthened estimate with $r=3$ and handle precisely two strips below. In the three-strip test a collapse still retaining at least two records uses the **basic** estimate for $n-1$, without any assumption that the merged counts come from actual nested boxes. A collapse to one is covered as well, since the previous basic estimate is at most $f_{n-2}<1$ for the sizes in use, and a direct collapse from at least three strips to one loses at least two counts.

The routine `bound(n,r)` follows the logarithmic rounding and multiplier proof in the companion note. To require at least $r$ edges, its state $d[i][s]$ requires at least $s$ edges ending at vertex $i$. When taking a positive edge from $p$ to $i$, the predecessor needs at least $s-1$ edges, or at least one if $p>0$. The final guarantee is the larger of the basic bound and the minimum over the paired and three-or-more cases. At vertex zero, missing edges cost $2(\lambda-5\epsilon)$ each in unscaled units, rounded down as in the source. This is legitimate because any missing positive edges have become zero-width edges. Nonnegative additional zero-edge costs can be discarded. The program uses exact $f_j$ in the mathematical induction and floors them only for the numerical lower bounds.

## 2. Coupling the two sweeps for exactly two strips

The first vertical and horizontal boxes share a lower left corner and have the same height. Call their areas $V\le W$ and their point counts $j\le k$. The smaller contains only points of the larger. The other endpoint has the same structure after exchanging coordinates. We need a lower bound on the sum of the two optimal covered areas for each pair. With $j=1$ use $Vf_j+Wf_k$.

For $j\ge2$, put $C_j=f_{j-1}=j/[2(j-1)]$ and define $C_k$ similarly. If the **large** box has multiple internal record lows after its own origin, use $Vf_j+WG_k$. This alternative requires $k\ge3$.

Otherwise the large box has just one internal record low. Its nonorigin point with least abscissa lies in the smaller box and has the least height among all nonorigin points of the large box. Thus it is also the unique internal record low of the small box. Its normalized coordinates are $(u,z)$ in the smaller and $(\rho u,z)$ in the larger, where $\rho=V/W$. In the reflected pair the same argument uses least ordinate. The child bound with coordinates $(a,z)$ is
$$b_j(a,z)=\max(a,z)+C_j(1-a)(1-z).$$
As a function of $a$ this is minimized at $a=z$. The sum $Vb_j(u,z)+Wb_k(\rho u,z)$ is piecewise linear in $u$ with a minimum on the full real line at $z$ or $z/\rho$. At the first breakpoint the excess over separate minima is $(W-V)C_k z(1-z)$. At the second it is $(W-V)z[1-C_j(1-z)]$. Both are at least $(W-V)(1-C_j)z(1-z)$. Thus this case gives the bound
$$
\min_{0\le z\le1}
\big\{V[z+C_j(1-z)^2]+W[z+C_k(1-z)^2]+(W-V)(1-C_j)z(1-z)\big\}.
$$
Take the least of all applicable alternatives. Every alternative is an infimum of linear forms in $V,W$ whose coefficients lie in $[0,1]$. In particular, subtracting $(1-C_j)z(1-z)$ from the smaller coefficient preserves nonnegativity. Adding it to the larger coefficient leaves at most $z+(1-z)[C_k(1-z)+(1-C_j)z]\le1$. These facts permit clipping and the reduction to equality: fix any such coefficients, then minimize the bound over the coordinates. Alternatively the infimum is concave in the coordinate being varied and a minimum occurs at an endpoint. At coinciding records each pair's combined bound is still at least the basic bound since the added excess is nonnegative. The resulting one-strip lower bound is at least $f_{n-1}$ because both original counts per sweep are positive and at most $N-1$.

In the remaining equality case write $X=x_2$, $Y=h_1$, $A=XY$. The areas of the first pair are
$$V=X(1-Y)^2,\qquad W=(1-XY)(1-Y).$$
The other pair exchanges X and Y. If the two small counts are $j,l$, the large counts are $N-l,N-j$, respectively. The two small boxes are disjoint, so $j+l\le N$.

## 3. Finite check for two strips

Round X and Y independently to neighboring multiples of $1/R$ with their original expectations, using $R=100$. The product $XY$ is unbiased. Each of the first pair's two areas rises in expectation by $X\operatorname{Var}(Y)\le1/(4R^2)$. The other pair has the analogous bound. For a minimizing set of coefficients at the continuous coordinates, evaluate the same forms at the grid points. Their expected increase, after averaging the two sweeps, is at most $1/(2R^2)$. Taking the minimum over alternatives on the grid can only decrease that expectation. Thus the grid minimum minus $1/(2R^2)$ is a certified lower bound.

The routine `paircost` clears the coefficient denominators with 5040 and evaluates the single-strip quadratic minimum on $z\ge0$, a safe relaxation. Its variable `a` is positive if $W>0$, since $C_k>1/2$ and $1-C_j<1/2$. The routine uses 128-bit products and downward integer division. The input areas are multiplied by $R^3$. The routine `pairbound` tests all count choices and all grid points. In the output the positive integers use scale $10^8$. Zero marks an unused test.

| $n$ | At least three strips | Paired two-strip calculation | Required fraction |
|---:|---:|---:|---:|
| 10 | 0.55635613 | 0.55459162 | 0.55000000 |
| 11 | 0.54894752 | 0.54854626 | 6/11 |
| 12 | 0.54297016 | 0.54294286 | 13/24 |

## 4. The equality case

In each size from three through twelve the certified $G_n$ is strictly larger than $f_n$. Consider any sequence of general-position inputs with optimum tending to $f_n$. Eventually $m=1$ (automatic for two points). Writing $(a,b)$ for the first point after the origin, the one-strip estimate before clipping is
$$
\max(a,b)+f_{n-1}(1-a)(1-b)\ \ge\ A+f_{n-1}(1-A)^2
=f_n+f_{n-1}(A-1/n)^2,
$$
where $A=\max(a,b)$. The gap in the inequality is $f_{n-1}(1-A)|a-b|$. Thus $a,b\to1/n$. The normalized child optima must tend to $f_{n-1}$ because the child areas stay bounded away from zero and we can use an optimal child packing together with the origin rectangle. Induction, starting from the singleton, forces convergence to the equally spaced diagonal, in order of increasing abscissa. If an input with ties or boundary points attains equality, perturb it into general position. The perturbed optima must converge to $f_n$, since a subsequence with a larger limiting value would give a better packing of the limiting input by compactness. This proves uniqueness in all cases.

For reproduction, keep assertions enabled.

```sh
clang++ -O3 -std=c++17 SharpTwelve.cpp -o sharp
./sharp > reproduced-sharp.txt
diff -u SharpTwelve.txt reproduced-sharp.txt
```
