# An additive Hirsch bound in terms of the second g-number

December 16, 2026 · Unrefereed research draft · Partial Lean verification

[Paper (PDF)](additive-hirsch-revised.pdf) · [LaTeX](additive-hirsch-revised.tex) · [Lean](AdditiveHirsch.lean) · [Python](check_hirsch.py) · [Verification record](Verification.md) · [Archive with logs and checksums](additive-hirsch-verification.zip)

## Results

Let $K$ be a simplicial homology sphere over a fixed field, of rank $d \ge 4$ on $n$ vertices. Its facets have $d$ vertices. Write $g=g_2(K)=f_1(K)-dn+\binom{d+1}{2}$. Let $D^*(K)$ be the maximum diameter of its facet adjacency graph after deleting at most one node.

**Theorem 1.1.** For $g\ge 1$, set $N=8(g+1)^3$. Then

$$
D(K) \le D^*(K) \le n-d+g^2 N^{1+\log_2 N}.
$$

For $g=0$, the bound is $D^*(K)\le n-d$. Thus the additive error depends only on $g_2$, uniformly in the rank and the number of vertices.

**Theorem 1.2.** If the bound $D^*(K)\le n-d$ fails for some sphere with $g_2\le G$, there is a prime counterexample of rank at most $2G+1$ on $O(G^2)$ vertices. For $G=7$ the cutoff is **rank at most 15 and at most 65 vertices**. The exact inequality at seven remains open here. The finite test allows one forbidden facet, so a violation need not violate the ordinary Hirsch bound.

## Proof outline

Connected sums, vertex links and short edge contractions reduce a smallest counterexample to a prime sphere with disjoint endpoint facets. Connectivity of its vertex graph gives an average of paths through vertex stars. A stress count bounds the total contribution of the links. In high rank, these estimates close the induction on the additive error. In lower rank they bound the number of vertices in terms of $g_2$, allowing a Kalai–Kleitman layer estimate. The sharper finite test uses the classification of links with $g_2=1$.

The paper builds on the [earlier nonrevisiting argument](../g2-five/). Its distance estimates allow repeated visits to a vertex star. Section 6 and the [verification record](Verification.md) compare the results with earlier work and discuss the limits of the literature search. The paper contains the full bibliography.

## Reproduce the checks

From this directory, use Lean 4.19.0 with Std (no mathlib dependency), Python 3.13.6 with assertions enabled, and Tectonic.

```sh
lean -DwarningAsError=true AdditiveHirsch.lean
python3 check_hirsch.py
tectonic additive-hirsch-revised.tex
```

Expect 13 Lean axiom reports using only standard axioms, and a final Python line of `All checks passed.` The [archive](additive-hirsch-verification.zip) includes both check logs. To verify the archived files, extract it into an empty directory and run `shasum -a 256 -c SHA256SUMS` there before rebuilding.

Lean checks path lifting, connected sums, averaging, numerical induction and the finite reduction under explicit hypotheses. The passage from homology spheres to these hypotheses remains in the written proof. This includes geometric incidences, duality, rigidity, the algebraic count, the structural bounds on links and the layer estimate. Neither theorem has an end-to-end Lean proof here.

Python checks 35 examples and 1,239 individual facet deletions, covering 5,047,262 ordered pairs across the intact and modified graphs. The examples do not exhaust the finite test.

## Attribution and status

Anand Kulkarni directed the research. OpenAI Codex developed the proof, wrote the paper and prepared the verification files, with additional AI review. The draft has not been peer reviewed. No independent human verification of the proof is claimed.
