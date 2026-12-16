# Nonrevisiting paths and diameter bounds for small second g-number

[Proof (PDF)](earlier.pdf) · [Self-contained LaTeX](earlier.tex) · [Python checker](check_small.py)

**August and September 2026. Edited archival edition, December 16, 2026.**

For a simplicial homology $(d-1)$-sphere on $n$ vertices over a fixed field, put $g_2=f_1-dn+\binom{d+1}{2}$, where $f_1$ counts edges. Assume $d\ge4$.

- **July and August.** For $g_2\le2$, every pair of facets has a path that never returns to a vertex after leaving it. The dual diameter is at most $n-d$.
- **September.** For $g_2\le3$, the dual diameter is at most $2(n-d)$. This improves the August draft’s $15n$ estimate.

## Proof and history

The first argument constructs paths through subdivisions, connected sums and a change to a ball of three facets. The second bounds distances in edge links using treewidth, treats the structural cases at $g_2=3$, and handles rank four by counting disjoint neighborhoods along a shortest path. The treewidth criterion in Theorem 4.1 is also useful independently.

The [December extension](https://github.com/anandkulkarni/math/tree/main/g2-five) treats the stronger nonrevisiting property through $g_2=5$. This edition preserves the earlier arguments independently of that extension. The unrestricted polynomial Hirsch problem remains open.

## Reproduction

Run these commands in this folder. Tested with Tectonic 0.17.0 and Python 3.13.6. The checker needs only the standard library and generates all examples internally.

```sh
tectonic earlier.tex
python3 check_small.py
```

The expected output is

```text
g2=0: 6 examples, 370 ordered distinct pairs, nonrevisiting
g2=1: 15 examples, 6450 ordered distinct pairs, nonrevisiting
g2=2: 16 examples, 10980 ordered distinct pairs, nonrevisiting
g2=3: 12 examples, 11610 ordered distinct pairs, ordinary distance <= 2(n-d)
```

These 49 examples include joins, simplex and cross-polytope boundaries, and stellar subdivisions in ranks four through six. The script checks all ordered pairs of distinct facets in each example. At $g_2=3$ it tests only ordinary distances. The general proofs are analytic.

## Sources and attribution

The paper uses [Nevo and Novinsky](https://arxiv.org/abs/0804.1813), [Zheng](https://arxiv.org/abs/1607.05757), and [Basak and Sarkar](https://arxiv.org/abs/2206.01117). The local-change approach grew out of [work by Sandeep Koranne and Anand Kulkarni](https://arxiv.org/abs/0908.1619). The paper gives the remaining references.

Anand Kulkarni directed the project. In OpenAI Codex, **GPT-5.6 Sol** developed the July and August proof through $g_2=2$. **GPT-6 Astra** developed the September treewidth argument and the $2(n-d)$ bound through $g_2=3$. OpenAI ChatGPT edited this edition, produced the accompanying checker and ran additional AI checks in December. The checker passed. The proofs have not been formally verified or peer reviewed. No claim of priority is made.
