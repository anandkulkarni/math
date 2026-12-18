# A join bound for graph associahedra

18 December 2026 · [Paper](Cograph.pdf) · [LaTeX](Cograph.tex) · [Lean](Cograph.lean)

Anand Kulkarni directed the investigation. OpenAI ChatGPT in Codex developed the argument, wrote the note and formalized the permutation proof. This preprint has not been peer reviewed.

**Theorem.** If a cograph has $m$ edges, its graph associahedron has diameter at most $2m$.

This gives an affirmative answer to Question 1 in §7 of [Cardinal, Pournin and Valencia-Pabon, *Diameter estimates for graph associahedra*](https://arxiv.org/pdf/2106.16130). We extend the two routes in their Lemma 9 from complete bipartite graphs to arbitrary joins. Each route exposes each factor as a suffix once. That is when we can change its internal search tree at the cost of its own diameter.

## Elimination orders

Write $D(F)$ for the diameter of the flip graph of maximal tubings of a finite simple graph $F$. For a disjoint union this graph is the Cartesian product of the factor flip graphs, since a tube lies in one component and a flip changes a single tube. Thus diameters add. We include the fixed component tubes throughout, as in §1 of the cited paper.

Read a permutation from left to right. At each deletion record the component of the vertex being deleted in the graph still present, including that vertex. The resulting tubes are exactly the descendant sets of the recursive search forest obtained by taking the first vertex in each component as its root. Every maximal tubing occurs this way by the search-tree correspondence, since one may list ancestors before descendants.

Two facts suffice.

1. **Swapping neighbors costs at most one flip.** Only the two deletion steps can change. If the vertices are in different remaining components, their tubes are simply recorded in the opposite order. Otherwise the first tube is the same whole component in both orders. Only the second tube changes, so the maximal tubings differ by one flip.
2. **A fixed prefix permits arbitrary suffix paths.** For a fixed ordered prefix, all its tubes are fixed, since the vertex set remaining at each of those steps is fixed. All later tubes are exactly those of the induced graph on the suffix. Each suffix flip therefore lifts to one flip. Different orders giving the same suffix tubing may be interchanged at no cost, since they represent the same vertex.

## The join inequality

Let $G,H$ have disjoint vertex sets of sizes $p,q$. Their join adds every edge between the two sets. We claim
$$
D(G\vee H)\le D(G)+D(H)+2pq.
$$

Choose orders $x,y$ for any two vertices. Write $g_x,h_x$ for the respective subsequences of $x$, and similarly for $y$. Let $r_x$ count pairs with the $H$ vertex before the $G$ vertex in $x$. Relabel the endpoints so that $r_x\le r_y$.

Follow the route
$$
x\to g_x h_x\to g_x h_y\to h_y g_x\to h_y g_y\to y.
$$
Stable partitioning takes $r_x$ adjacent swaps. Change the suffix on $H$ in at most $D(H)$ flips. Exchange the blocks in $pq$ adjacent swaps, then change the suffix on $G$ in at most $D(G)$ flips. Finally undo the stable partition of $y$ with $H$ first in $pq-r_y$ swaps. Consequently the **distance of the chosen pair** is at most
$$
D(G)+D(H)+2pq-(r_y-r_x).
$$
Dropping the saving and maximizing proves the claim.

## Cographs

A single vertex has diameter zero. Disjoint union preserves the bound by additivity. At a join the inequality gives
$$
D(G\vee H)\le 2|E(G)|+2|E(H)|+2pq=2|E(G\vee H)|.
$$
These operations generate all nonempty cographs, proving the theorem. The coefficient is sharp. Theorem 9 of the cited paper gives $D(K_{p,q})=2pq$ for $q\ge 4p+1$ and $p\ge 1$. These graphs are joins of independent sets.

## Verification and scope

The companion file Cograph.lean uses only Lean 4.19.0 and Std. Run `lean Cograph.lean`. The theorem `Cograph.diameter` gives a path of budget at most twice the edge count between every two permutations of the leaves of every binary cotree. The theorem `compose` proves the corresponding bound for arbitrary factor swap budgets. The code uses a conservative cost, so it need not compute exact distances.

Here is the translation from the formal model. Each leaf is one vertex. At an internal node the two summands tag disjoint vertex sets, and the flag $k$ is zero for union or one for join. The edge count increases by $kpq$. A cross-factor swap is free only for union. A same-factor swap is charged one if any opposite vertex remains, and otherwise uses the child cost. By induction every free swap is between vertices in distinct remaining components. Adding a prefix to a path preserves this assertion because the prefix is already deleted. Reversal, concatenation and budget enlargement preserve the distance bound. Thus every formal path projects to a walk of at most its budget by fact 1 above.

Lean checks the permutation construction and cotree induction. The interpretation as graphs, the projection to tubings and the standard polytope correspondence are supplied in prose. The kernel reports only propext and Quot.sound for the final theorem. The same audit holds for the composition theorem. No mathlib dependency is required. A search on 18 December 2026 found no prior general proof. Priority remains uncertain.


To build the paper, run `tectonic Cograph.tex` from this directory.
