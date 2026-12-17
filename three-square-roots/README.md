# Three square roots near an integer and exact Euclidean tours

[Proof (PDF)](ThreeRoots.pdf) · [LaTeX](ThreeRoots.tex) · [Lean (partial)](ThreeRoots.lean) · [Exact Python checks](check_three_roots.py)

**December 16, 2026.** Anand Kulkarni selected the question and directed the investigation. OpenAI ChatGPT working in Codex developed the proofs, wrote the note and code, and ran the checks. Human mathematical review is pending. The note has not been peer reviewed. Priority is unconfirmed.

## How close can three positive square roots come to an integer?

Let $d_3(N)$ be the least nonzero distance from $\sqrt a+\sqrt b+\sqrt c$ to an integer over positive integers $a,b,c\le N$. The note proves

$$d_3(N)=\Theta(N^{-7/2}).$$

The construction approaches an integer from below. In [Steinerberger’s problem 31](https://faculty.washington.edu/steinerb/openproblems.pdf#page=33), the lower bound has exponent $7/2$ and the example has exponent $5/2$. [Dubickas, Theorem 4](https://doi.org/10.1016/j.jco.2024.101866) obtains $7/2$ for mixed signs. [Korsky, Proposition 5.2](https://arxiv.org/abs/2605.27233) gives an all-positive example of order $N^{-5/2}$.

**Proof idea.** The eight sign choices in $m\pm\sqrt a\pm\sqrt b\pm\sqrt c$ give an integer product. At a nonzero near miss, the other seven factors are positive and at most $7\sqrt N$. To attain that bound up to a constant, take $t+s\sqrt 3=(2+\sqrt 3)^j$ for $j\ge 1$ and set

$$m=8s,\quad a=16s^2-8,\quad b=4s^2+5-4t,\quad c=4s^2+5+4t.$$

The product stays exactly 82,944. The gap is asymptotic to $9/(256s^7)$. The next value of $s$ is at most $4s$, which covers every sufficiently large $N$.

## What this tells us about Euclidean TSP

The note proves equivalence of **NP membership** for three problems with binary-encoded inputs.

1. Exact Euclidean TSP in the plane with rational coordinates and budget.
2. The same question on the fixed parabola $y=x^2$, even with the optimal cyclic order supplied.
3. Given integer vectors $v_i$ in the plane and an integer $K$, decide whether $\sum_i \lVert v_i\rVert_2\le K$.

Each input vector is encoded as a chord after rational rotation and common scaling. Three rational-length chords fill each gap. The convex hull order gives an optimal tour, and its length is a known rational offset plus the scaled sum. In the other direction, guess a tour and verify its edge sum. This does not establish NP-hardness on the parabola.

The sharp three-root result allows unrestricted integer radicands. Two Pell radicands are always sums of two squares. The third can fail that test. At index 23 all three work, giving a five-city integer instance whose optimal tour beats the budget by about $1.7361\times10^{-90}$. Page 2 contains the coordinates and budget. The checker includes the same data. Page 4 gives an infinite six-city family in three dimensions.

## Reproduction

From this directory, use Tectonic 0.17.0 with a standard TeX bundle, Lean 4.19.0 with Std only (no mathlib), and Python 3.9 or later with its standard library.

```sh
tectonic -X compile ThreeRoots.tex
lean ThreeRoots.lean
python3 check_three_roots.py
```

With the TeX bundle cached, add the flag `--only-cached` after `compile` for an offline build. Python should print

```text
Pell identities verified for j = 1 through 500.
All 12 undirected tours verified. Exactly one has length below K.
17361280440 < 10^100 (K - OPT) < 17361280443
Verified 625 rational connector tests and four exact encodings.
```

**Lean scope.** The build passed. The theorems `sequence`, `values`, `estimates` and `at_scale` check the Pell recurrence, integer product, radicand bounds and scale selection. Given nonnegative roots satisfying the square equations, `small_gap` proves positivity and an upper bound of $82944/s^7$ under the explicit ordered-arithmetic hypotheses in `Laws`. The source does not instantiate that interface over the reals. The axiom reports for these results use only subsets of `propext`, `Classical.choice` and `Quot.sound`. The integer brackets in `five_city_certificate` use no axioms. The source has no proof placeholders.

**Written proofs and finite checks.** The general lower bound, leading constant, geometric arguments and complexity reductions are outside Lean. Python checks finite instances using integers and rational arithmetic. No external data are needed.

## Open questions

[Fortnow’s original question](https://blog.computationalcomplexity.org/2003/02/traveling-salesman-on-plane.html) remains open. Is there a polynomial-size certificate for a positive answer to the planar vector comparison with arbitrarily many terms? Do infinitely many indices of this Pell family yield three planar lattice lengths?

Further background includes [Steinerberger on the integer-target problem](https://arxiv.org/abs/2401.10152) and [Choudhry’s rational-chord criterion](https://doi.org/10.1216/rmjm/1181069460).
