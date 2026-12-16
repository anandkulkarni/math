# Nonrevisiting paths in homology spheres with second g-number at most five

[Proof (PDF)](nonrevisiting-g2-five.pdf) · [Self-contained LaTeX](nonrevisiting-g2-five.tex) · [Python checker](check_expansions.py) · [Earlier results](https://github.com/anandkulkarni/math/tree/main/g2-small)

**Research draft, December 16, 2026.** Let $K$ be a simplicial homology $(d-1)$-sphere over a fixed field, with $n$ vertices, $f_1$ edges and $d\ge4$. The proposed theorem states that if

$$
g_2(K)=f_1-dn+\binom{d+1}{2}\le5,
$$

any two facets are joined by a path that never returns to a vertex after leaving it. Each step introduces a new vertex, so the dual diameter is at most $n-d$. The five-dimensional cross-polytope boundary attains equality at $g_2=5$.

## Proof outline

1. Reduce a minimal counterexample by gluing, stellar subdivision and passage to vertex links.
2. Lift a nonrevisiting path through an edge expansion when any two facets in the edge link can be joined by exchanging just their differing labels.
3. Show that if every edge at a vertex fails the link condition, its closed neighborhood supports at least three independent stresses under the hypotheses of Lemma 5.1.
4. Count the restrictions of stresses at two nonadjacent vertices. At equality two large cliques force a small case. An admissible contraction with a larger edge link would leave a sphere with $g_2\le2$, whose low-degree vertices rule out the remaining possibilities.

## Scope and prior work

The proposed extension is the uniform result at $g_2=3,4,5$. Known hypotheses such as [flagness](https://arxiv.org/abs/1303.3598) or [at most five excess vertices](https://arxiv.org/abs/1807.03030) need not hold. [Basak and Sarkar](https://arxiv.org/abs/2302.02355) treat the same numerical threshold in dimension four through a structure theorem. Section 7 discusses these comparisons, the earlier cases, and precedents for the matrix and stress arguments.

The proof uses the classifications of [Nevo and Novinsky](https://arxiv.org/abs/0804.1813) and [Zheng](https://arxiv.org/abs/1607.05757) only through $g_2=2$. The case $g_2=6$ remains unresolved by this argument. The theorem would not settle the general polynomial Hirsch problem.

## Reproduction

Run these commands in this folder. Tested with Tectonic 0.17.0 and Python 3.13.6. The script generates its own inputs and uses only the standard library.

```sh
tectonic nonrevisiting-g2-five.tex
python3 check_expansions.py
```

The expected final lines are

```text
Total expansions and ordered pairs: (994, 951504)
Rank-five cross-polytope: 992 ordered pairs, diameters [5, 5]
```

The checker compares ordinary distances and shortest nonrevisiting distances on nine specified families of labeled cycle-join expansions in ranks four and five. It records the current facet and all previously dropped vertices, forbidding re-entry. The count includes isomorphic copies. It also checks the sharp cross-polytope example separately. The analytic proof uses no enumeration.

## Attribution and status

Anand Kulkarni directed the project. The earlier arguments came from GPT-5.6 Sol and GPT-6 Astra in OpenAI Codex. OpenAI Codex developed the December extension, wrote the paper and checker, and conducted independent AI reviews. The checker passed. The proof has not been peer reviewed or formally verified. The literature search found no earlier proof of the full statement, and priority remains provisional.
