# Anchored rectangle packing through 27 points

**Claim.** Every set of at most 27 points in the unit square including the origin admits a lower-left anchored packing covering at least half the square. For $1\le n\le9$ the sharp guarantee is $(n+1)/(2n)$. This is a computer-assisted argument. The attached source is part of the proof.

A rectangle has its assigned point at the lower left and contains no point in its interior. Interiors are pairwise disjoint. We allow zero area. It suffices to consider points other than the origin with distinct coordinates in the open square. Take limits after perturbation, using compactness of the finite list of upper-right corners. Any violation by an interior point or interior overlap in a limit would persist under small perturbations.

## 1. Average two different packings

Write $N=n-1$ and assume nonincreasing guaranteed fractions $f_j$ for $1\le j\le N$. Each guarantee applies to any rectangular box after rescaling its two coordinates. Sort nonorigin points by increasing horizontal coordinate and take the successive record lows in height $(x_i,h_i)$, $1\le i\le m$. Set $x_{m+1}=h_0=1$. The largest empty origin rectangle has area
$$A=\max_{0\le i\le m} x_{i+1}h_i.$$
Indeed, its height is bounded by the lowest point strictly to the left of its right edge. It misses the interiors of all quadrants northeast of record points.

One packing uses vertical boxes $[x_i,x_{i+1}]\times[h_i,1]$. Another uses horizontal boxes $[x_i,1]\times[h_i,h_{i-1}]$. Allocate points using half-open intervals in the cut direction. Each box has its own origin and each family accounts for all N points. Write $j_i,k_i$ for their counts, respectively. Both sums are N. In each packing add the origin rectangle. The optimum is at least the average of the two guarantees.

Replace $x_i,h_i$ by their maxima with A to discount the areas credited to the boxes. The coordinate differences can only shrink, as can the other side lengths. Products $x_{i+1}h_i$ remain at most A, and now $x_1=h_m=A$. Thus twice the optimum is at least
$$
2A+\sum_{i=1}^m [ f_{j_i}(x_{i+1}-x_i)(1-h_i)
                    +f_{k_i}(h_{i-1}-h_i)(1-x_i)].
$$

**Reduction to equality.** Minimize this expression over ordered coordinates satisfying these inequalities and positive count vectors with the two specified sums. Among minimizers take the fewest strips. If two consecutive record abscissae coincide, merge them, keeping the lower height and summing the two counts in each direction. One vertical width was zero and the two horizontal widths were equal. Nonincreasing $f_j$ makes the cost no larger. Hence the record abscissae are distinct. For each $2\le i\le m$, the objective is affine in $x_i$ on
$$[x_{i-1},\min(x_{i+1}, A/h_{i-1})].$$
Its minimum is attained at an endpoint. The lower endpoint and any coincidence with the next record would permit merging. If the upper endpoint is 1, then $h_{i-1}=A$. Consequently we can require $x_i h_{i-1}=A$ throughout. This argument concerns a lower bound, so the relaxed counts need not come from actual points.

For one strip the guarantee is $A+f_N(1-A)^2\ge1-1/(4f_N)$, including the step from one to two points. In particular, if $f_N=(N+1)/(2N)$ this gives the desired sharp guarantee for $n=N+1$.

For $m\ge2$ each count is at most $n-m$. Each family's total area is
$$1-A-A\sum_i(1-x_i/x_{i+1})\ge1-(m+1)A.$$
Hence if $A\le1/300$ the guarantee is at least $f_{n-m}-((m+1)f_{n-m}-1)/300$. The program checks these bounds directly. Below assume $m\ge2$ and $A>1/300$.

## 2. Rounding the logarithms

Let $T=-\log A$ and $t_i=\log(x_{i+1}/A)$ for $0\le i\le m$. These run from 0 to T. For a consecutive pair $p=t_{i-1},q=t_i$ set
$$X=e^{q-T},\qquad Y=e^{-p},\qquad R=e^{p-q}.$$
The vertical and horizontal areas are $V=(X-A)(1-R)$ and $W=(Y-A)(1-R)$. Twice the objective guarantee is
$$2A+\sum_i(f_{j_i} V_i+f_{k_i} W_i).$$

Put $H=120$, $\delta=\log(1+1/H)$, $\epsilon=1/(8H^2)$. Round every t, including T, to an adjacent multiple of $\delta$ with the correct expectation. Use the same uniform $U\in[0,1)$ for all roundings via $t'=\delta\lfloor t/\delta+U\rfloor$. Order is preserved. A rounded difference has range length at most $\delta$. For any bounded random variable Z of range length b,
$$0\le E[e^Z]-e^{E[Z]}\le (b^2/8)E[e^Z].$$
Indeed the second derivative of $\log E[e^{sZ}]$ is the variance under exponential weighting, at most $b^2/4$ by comparison with squared distance to the range midpoint. Integrate twice from 0 to 1, then use $1-e^{-x}\le x$.

Expand $V=X-XR-A+AR$ and similarly for W. The negative terms can only lower expectations by convexity with their signs included. For the positive terms, the rounded logarithms of X, Y and A have range length at most $\delta$. The logarithm of AR has range length at most $2\delta$. Using $f_j\le1$ and $\delta\le1/H$, the continuous objective is therefore at least the expected value of the following expression evaluated on the rounded data:
$$
2A(1-\epsilon)+\sum_i [ f_{j_i}V_i+f_{k_i}W_i-\epsilon(X_i+Y_i+8AR_i)].
$$
This inequality justifies checking all rounded paths with the correction included. If the rounded A alone minus $\epsilon(1+5N)$ meets the current target, this suffices even if all edges have width zero.

## 3. Finite path calculation

Index rounded coordinates by integer multiples of $\delta$. For a fixed rounded terminal index L choose any $\lambda\ge5\epsilon$. Add $\lambda(\sum_i(j_i+k_i)-2N)=0$ and relax both count sums. At each positive edge from p to q minimize
$$
\min_{1\le j<N}(f_j V+\lambda j)
+\min_{1\le k<N}(f_k W+\lambda k)
-\epsilon(X+Y+8AR).
$$
An edge with coincident endpoints costs at least $2(\lambda-5\epsilon)\ge0$. Ignore such edges except that a direct edge from 0 to L must include at least one such charge because the original number of strips was at least two. Start the shortest path at cost $2A(1-\epsilon)-2\lambda N$ and minimize over earlier indices at each vertex. Divide the answer by two. Each multiplier gives a valid bound. The search over multipliers is only a means of choosing stronger witnesses.

The program uses $S=10^8$ and stores $F_j=S f_j$ and $S\lambda$ as integers. It encloses $e^{-k\delta}$ by iterated downward and upward rounding of multiplication by $120/121$ on this scale, in arrays x and z. Stop when the upper endpoint is at most $1/300$, so every rounded terminal index occurs in the test. V and W are rounded down using lower bounds for their nonnegative factors. The subtracted correction uses upper bounds and rounds up. Dynamic costs have scale $S^2$. All accepted positive final quotients round down.

The count minimizations are linear functionals on $(j,F_j)$ with nonnegative coefficient on $F_j$, so only the lower convex hull is needed. For fixed q both area proxies are nondecreasing as p runs backwards. On the hull, moving to the next vertex whenever it lowers the cost gives the minimum, and the minimizing index never needs to move back. This is an exact speedup.

For $n\le9$ the program tests the multi-strip bounds against the ceiling of $S(n+1)/(2n)$, and uses the exact one-strip induction. It then stores the floor as a conservative guarantee for future multi-strip steps. Equally spaced diagonal points $(i/n,i/n)$, $0\le i<n$, show sharpness. Each rectangle before the last has width or height at most $1/n$ because of its successor. The sum of the individual area maxima is $(n+1)/(2n)$, attained by vertical strips.

## Reproduction

Compile and run without disabling assertions.

```sh
clang++ -std=c++17 -O3 TwoDirections.cpp -o two
./two > reproduced.txt
diff -u TwoDirections.txt reproduced.txt
```

The output gives conservative guarantees in units of $10^{-8}$. The bound at 28 falls below half. This gives no counterexample and says nothing conclusive about larger sets. No Lean verification or claim of priority is made.
