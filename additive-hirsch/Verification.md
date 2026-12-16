# Verification record for An additive Hirsch bound in terms of the second g-number

Revised December 16, 2026. Research directed by Anand Kulkarni. OpenAI Codex developed the proof and ran the checks, including additional AI reviews. The manuscript is unrefereed.

## What the proof claims

For a finite simplicial homology sphere of rank $d\ge4$ over a fixed field, let $H=n-d$ and $g=g_2=f_1-dn+\binom{d+1}{2}$. Write $D^*$ for the largest dual diameter after deleting at most one facet node.

* Theorem 1.1 bounds $D^*-H$ by a function of $g$ alone. For $g\ge1$ the function is $g^2 N^{1+\log_2 N}$ with $N=8(g+1)^3$. At zero it vanishes.
* Theorem 1.2 reduces the assertion $D^*\le H$ at $g\le G$ to a finite test. A violation would have a witness of rank at most $2G+1$ on $O(G^2)$ vertices. At $G=7$ the cutoff is rank 15 and 65 vertices. The previous 197-vertex cutoff also follows from the weaker count.

The cutoff is existential. We have not enumerated the candidates or proved the exact inequality at seven. A witness for $D^*>H$ can in principle have ordinary diameter at most $H$.

## Reproduction

Run from the directory containing the sources. The checks use Lean 4.19.0 with its bundled Std library, Python 3.13.6 with its standard library, and Tectonic for the PDF. Keep Python assertions enabled.

```sh
lean -DwarningAsError=true AdditiveHirsch.lean
python3 check_hirsch.py
tectonic additive-hirsch-revised.tex
```

The verification archive includes the two program logs and SHA256SUMS. Run `shasum -a 256 -c SHA256SUMS` before rebuilding to check the packaged files. A rebuilt PDF can differ in metadata.

## Proof coverage

| Part | Lean result | Input supplied by the written proof |
| --- | --- | --- |
| Contraction | `HirschLift.Diagram.transfer_of_routes` lifts walks at an extra cost of at most one, including endpoints on the split edge. | The diagram of surviving facets, incidences and local routes. The special result `transfer` also checks routes for a smaller class of interfaces. |
| Connected sum | `HirschLift.Gluing.gluing` proves the diameter estimate for abstract glued graphs. | Sphere splitting, crossing adjacencies and the detour around the gluing facet. |
| Averaging | `HirschAverage.signedAverage` proves the signed inequality through distance intervals and cut counts. | Connectivity after vertex deletions, facet incidence data, routing inside stars and the degree sum. |
| Additive error | `Hirsch.additiveTransfer` proves induction for numerical profiles. | The geometric reductions, bounds on stress dimensions and the small-size estimate from the layer argument. |
| Finite test | `Hirsch.finiteReduction` and `Hirsch.sevenReduction` prove the reductions for profiles under the specified hypotheses. | The stronger local inequalities in Lemma 4.1 enter as hypotheses for the 65-vertex bound. |

Lean exited successfully with warnings treated as errors. All 13 axiom reports used only subsets of `propext`, `Classical.choice` and `Quot.sound`. There are no proof placeholders. The step from actual spheres to the hypotheses above remains a mathematical argument. In particular Lean does not verify Alexander duality, generic rigidity, the Koszul calculation, the low-weight link classification or the layer estimate in this file.

## Finite checks

Two runs produced identical output. The Python checks cover 35 examples, all 1,239 individual facet deletions in those examples, and 5,047,262 ordered distinct facet pairs counting each deletion and the intact graphs. They include 19 prime averaging tests and 17 selected admissible contractions with drops in $g_2$ of zero, one and two. On the boundary of the cyclic four-polytope with ten vertices the ordinary diameter is five and the maximum after one deletion is six. Forbidding 0123 changes the distance between 0129 and 3456 from four to six. These are tests of specific examples.

## Priority assessment

I found no earlier statement of the rank-independent additive estimate or the finite reduction with one forbidden facet. The literature search cannot establish absolute priority. The search covered web and arXiv records for diameter bounds in terms of face numbers, stresses, missing faces and excess edges, along with facet deletions and dual graphs. The most relevant comparisons follow.

* [Novik, Corollary 4.3 in version 1](https://arxiv.org/html/1303.5885v1) uses a sum over links. For $r=1$ its proposed estimate is quadratic in $n$ and restricts $g_2$ to at most two. The [withdrawal notice](https://arxiv.org/abs/1303.5885) records a proof error. The present proof uses no conclusion from that paper.
* [Benedetti and Menara, Main Theorems B through D](https://arxiv.org/html/2611.08071v1) provide multiplicative bounds. Section 6 of the manuscript gives a family at $g_2=1$ where the missing-face overlap parameter grows without bound.
* [Nagel, Corollary 4.6](https://arxiv.org/abs/math/0512297) and [Novik and Zheng, Theorem 3.1](https://arxiv.org/abs/2505.20699) give precedents for the local missing-face inequality. No priority is claimed for that estimate.
* [Nevo and Novinsky](https://arxiv.org/abs/0804.1813) and [Zheng, Theorem 4.4](https://arxiv.org/abs/1607.05757) supply structural inputs. The stronger cutoff uses the classification in the ranks where it applies.
* [Kalai's 1991 chapter](https://doi.org/10.1090/dimacs/004/31) was located bibliographically. I could not inspect the full chapter. This remains a limitation of the priority check.

The lower-bound discussion in Section 5 depends on the [cited 2026 preprint](https://github.com/openai/math/blob/main/preprints/Superpolynomial-graph-diameter-of-simple-polytopes-November-24-2026/README.md). Neither of the two upper-bound theorems relies on it.
