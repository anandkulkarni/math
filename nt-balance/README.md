# A hypercube test for ultra NT-balance

30 December 2026 · [Paper](NTBalance.pdf) · [LaTeX](NTBalance.tex) · [Lean proof](NTBalance.lean) · [Python checker](verify_tang.py)

For each pair of vertices, count the vertices closer to one endpoint than to the other. In an NT-balanced graph the two counts tie for every pair. Ultra NT-balance asks for a tie even when a win must be by at least a specified number of steps, for every positive margin.

## Result

For a finite simple connected graph $G$ of diameter $D$, let $m=\max(0,D-3)$. Then

$$G\text{ is ultra NT-balanced}\quad\Longleftrightarrow\quad G\mathbin{\square}Q_m\text{ is NT-balanced}.$$

Here $Q_m$ is the binary hypercube and $Q_0$ is a point. More generally, for **any** $m$, testing ordinary balance on this Cartesian product is equivalent to testing wins by at least $1,2,\ldots,m+1$ steps on the original graph.

Each new binary coordinate shifts the comparison by one in either direction. Ordinary balance forces the sum of distances to a vertex to be constant. This gives one linear relation among the remaining comparisons. The largest possible margin already balances because only the two endpoints can realize it. These two facts give the dimension bound.

In particular, ordinary and ultra NT-balance agree through diameter three. At diameter four, the example in the paper has ordinary counts 10 and 10 for one pair but counts 7 and 6 for wins by at least two. The corresponding pair in its prism has counts 21 and 20.

## Prior work and scope

- [Linus Tang, *Extremal bounds on peripherality measures*](https://doi.org/10.47443/dml.2023.148) (2023), p. 207, Conjecture 6.3, numbered 6.8 in [arXiv v1](https://arxiv.org/abs/2306.15702v1). Tang also proves closure of ultra NT-balance under Cartesian products.
- [Luke Michael Ayre, *Distance balance can fail at a shifted threshold*](https://github.com/LuminaBench/solved-conjectures/blob/44e0407f07d250ee82c6bd9a2bf503223c9ff0b0/solves/nt-distance-balance/paper.tex) (LuminaBench, [2 December 2026](https://github.com/LuminaBench/solved-conjectures/commit/44e0407f07d250ee82c6bd9a2bf503223c9ff0b0)) already disproved the conjecture. Our independent search recovered the same graph. Both checkers verify the relabeling to his five-generator Cayley graph. The sharpness claim is about diameter. We make no claim of minimum order.
- [Jerebic, Klavžar and Rus, *On ℓ-distance balanced product graphs*](https://users.fmf.uni-lj.si/klavzar/preprints/main-sandi.pdf), Section 5, Theorem 3, study exact one-step margins for a complete factor and pairs at a prescribed distance.

The focus here is the general hypercube characterization and the sharp diameter cutoff. We found no earlier statement of these two results in the sources checked. This preprint has not been peer reviewed.

## Reproduce

Run from this directory. [lean-toolchain](lean-toolchain) pins Lean 4.19.0. The proof imports only Std. No Mathlib checkout or network access is needed once Lean is installed.

```sh
lean -DwarningAsError=true NTBalance.lean
python3 -B verify_tang.py
tectonic NTBalance.tex
```

The PDF was built with Tectonic 0.17.0 using its populated cache (`tectonic -C NTBalance.tex`). The Python checker uses the standard library and was tested with Python 3.15.3.

**Lean.** The file compiles with warnings treated as errors. The final axiom reports contain only subsets of `propext`, `Classical.choice` and `Quot.sound`. Finite checks use kernel reduction. There are no admitted lemmas or extra axioms.

| Declaration in NTBalance | Scope |
| --- | --- |
| `Network.Valid.shortest` | The enumerated vertices and local distance conditions certify shortest walks for the adjacency relation defined by distance one. |
| `Network.prism_edges`, `Network.Valid.cube_valid` | The prism has the Cartesian edge rule and iteration preserves valid graph distances. |
| `Network.cube_test`, `Network.hypercube_iff` | The full threshold equivalence and the dimension bound, for any diameter upper bound. Natural subtraction truncates at zero. |
| `Network.small_diameter` | Ordinary balance implies ultra NT-balance when all distances are at most three. |
| `Example.edge_rule`, `Example.relabeling`, `Example.regular` | Adjacency matches the construction, the two label maps are inverse and carry edges to Ayre’s generators, and every degree is five. |
| `Example.sharp`, `Example.product_fails`, `Example.product_counts` | A valid diameter-four example with the two different balance properties and a prism that fails ordinary balance. |

Lean uses a self-contained graph encoding. The vertex list contains each vertex exactly once, certified by counting distance-zero entries. The cube is defined by iterating the prism operation. The symmetry reduction and presentation of the six-row table are expository. Lean checks all pairs directly.

**Python.** The checker constructs the edges from scratch, checks the relabeling and runs breadth-first searches on the graph and its prism. It reports 24 vertices, 60 edges, diameter 4, all 276 unordered pairs balanced at threshold zero, 48 failing at some threshold, and the margin and prism counts above. It also prints the two distance rows and all six histograms in the paper.

Anand Kulkarni directed the investigation. OpenAI ChatGPT in Codex developed the proof, independently recovered the prior example and prepared the paper and verification code.
