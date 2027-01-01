# Math

Mathematical notes and computer-assisted proofs from Anand Kulkarni.

## Number theory

| Paper | PDF | LaTeX source | Verification | Data |
| --- | --- | --- | --- | --- |
| [The fifth term of OEIS A373348](https://github.com/anandkulkarni/math/tree/main/A373348) | [PDF](A373348/A373348.pdf) | [TeX](A373348/A373348.tex) | [Python](A373348/verify_A373348.py) | [b-file](A373348/b373348.txt) |
| [Three square roots near an integer and exact Euclidean tours](https://github.com/anandkulkarni/math/tree/main/three-square-roots) | [PDF](three-square-roots/ThreeRoots.pdf) | [TeX](three-square-roots/ThreeRoots.tex) | [Lean (partial)](three-square-roots/ThreeRoots.lean) · [Python](three-square-roots/check_three_roots.py) | [Five-city instance](three-square-roots/ThreeRoots.pdf#page=2) |

[OEIS A373348](https://oeis.org/A373348) asks which squarefree integers $k$ divide a number that has both $k$ decimal digits and exactly $k$ positive divisors. The first four terms are $1, 11, 206, 500015$. The fifth has 445 digits.

$$
a(5) = 442(10^{442}+961).
$$

The proof reduces the search to 736 exponent assignments. The [verifier](https://github.com/anandkulkarni/math/tree/main/A373348#verification) checks the search and a 52-step elliptic-curve primality certificate using only Python’s standard library. The conjecture about semiprimes remains open.

*December 16, 2026. Computational note. OpenAI Codex found the term, developed the proof, and wrote the verification code. The calculation was checked with exact arithmetic. The note has not been peer reviewed.*

**[Three square roots](https://github.com/anandkulkarni/math/tree/main/three-square-roots).** The smallest nonzero distance from a sum of three positive square roots of integers at most $N$ to an integer is $\Theta(N^{-7/2})$. A Pell family attains the bound. A separate reduction shows that exact planar Euclidean TSP belongs to NP if and only if it does for rational points on a fixed parabola. The membership question remains open.

*December 16, 2026. Anand Kulkarni directed the investigation. OpenAI ChatGPT in Codex developed the proofs and code. Lean 4.19.0 checked the Pell construction and gap estimate under explicit arithmetic hypotheses. Python checked all 12 five-city tours. The geometric arguments remain outside Lean. The note has not been peer reviewed.*

## Discrete geometry

| Paper | PDF | LaTeX source | Verification | Data |
| --- | --- | --- | --- | --- |
| [Simple crossings on the Archimedean spiral](https://github.com/anandkulkarni/math/tree/main/A401498) | [PDF](A401498/A401498.pdf) | [TeX](A401498/A401498.tex) | [Lean](A401498/A401498.lean) · [Python](A401498/verify_A401498.py) | [b-file](A401498/b401498.txt) |
| [Faces of spiral circles](https://github.com/anandkulkarni/math/tree/main/A401600) | [PDF](A401600/A401600.pdf) | [TeX](A401600/A401600.tex) · [Figure](A401600/face349.pdf) | [Python](A401600/verify_A401600.py) | [Certificates](A401600/faces.csv) |
| [Nonrevisiting paths and diameter bounds for small g₂](https://github.com/anandkulkarni/math/tree/main/g2-small) | [PDF](g2-small/earlier.pdf) | [TeX](g2-small/earlier.tex) | [Python](g2-small/check_small.py) | Generated in script |
| [Nonrevisiting paths in homology spheres with g₂ ≤ 5](https://github.com/anandkulkarni/math/tree/main/g2-five) | [PDF](g2-five/nonrevisiting-g2-five.pdf) | [TeX](g2-five/nonrevisiting-g2-five.tex) | [Python](g2-five/check_expansions.py) | Generated in script |
| [An additive Hirsch bound in terms of the second g-number](https://github.com/anandkulkarni/math/tree/main/additive-hirsch) | [PDF](additive-hirsch/additive-hirsch-revised.pdf) | [TeX](additive-hirsch/additive-hirsch-revised.tex) | [Lean (partial)](additive-hirsch/AdditiveHirsch.lean) · [Python](additive-hirsch/check_hirsch.py) | [Checks](additive-hirsch/Verification.md) · [ZIP](additive-hirsch/additive-hirsch-verification.zip) |
| [Two-neighborly simplicial 0/1-polytopes with 2d vertices](https://github.com/anandkulkarni/math/tree/main/neighborly-cube) | [PDF](neighborly-cube/NeighborlyCube.pdf) | [TeX](neighborly-cube/NeighborlyCube.tex) | [Lean (certificates)](neighborly-cube/VerifyCube.lean) · [Python](neighborly-cube/verify_cube.py) | [d = 10](neighborly-cube/ExtraData.lean) · [d = 12, 13, 15](neighborly-cube/CubeData.lean) |
| [A join bound for graph associahedra](cograph-diameter/) | [PDF](cograph-diameter/Cograph.pdf) | [TeX](cograph-diameter/Cograph.tex) | [Lean (partial)](cograph-diameter/Cograph.lean) | None |
| [A single interior point gives unbounded shortcuts in polygon flip distance](pointihedron/) | [PDF](pointihedron/Pointihedron.pdf) | [TeX](pointihedron/Pointihedron.tex) | [Lean (partial)](pointihedron/OrderedEars.lean) · [Replay](pointihedron/verify.js) · [Search](pointihedron/audit.js) | [348-gon](pointihedron/example-348.json) |
| [Lower-left anchored rectangles by switching to strips](AnchoredRectangles/) | [PDF](AnchoredRectangles/StripSwitch/StripSwitch.pdf) | [TeX](AnchoredRectangles/StripSwitch/StripSwitch.tex) | [Arithmetic](AnchoredRectangles/StripSwitch/switchcheck.py) · [Packing](AnchoredRectangles/StripSwitch/packing.py) | [Checks](AnchoredRectangles/StripSwitch/checks.txt) · [Tests](AnchoredRectangles/StripSwitch/packing.txt) |
| [Anchored rectangles with the original tiling](AnchoredRectangles/StripSwitch/companion/) | [PDF](AnchoredRectangles/StripSwitch/companion/TwoArms.pdf) | [TeX](AnchoredRectangles/StripSwitch/companion/TwoArms.tex) | [Arithmetic](AnchoredRectangles/StripSwitch/companion/armscheck.py) | [Checks](AnchoredRectangles/StripSwitch/companion/checks.txt) |
| [Limits of weighted tower estimates](AnchoredRectangles/StripSwitch/companion/) | [PDF](AnchoredRectangles/StripSwitch/companion/Limits.pdf) | [TeX](AnchoredRectangles/StripSwitch/companion/Limits.tex) | [Upper bounds](AnchoredRectangles/StripSwitch/companion/limits.py) · [Lower bound](AnchoredRectangles/StripSwitch/companion/uniform.py) | [Bounds](AnchoredRectangles/StripSwitch/companion/bounds.txt) · [Checks](AnchoredRectangles/StripSwitch/companion/uniform.txt) |
| [A finite calculation for 32 lower-left anchors](AnchoredRectangles/#two-finite-results) | [PDF](AnchoredRectangles/ThirtyTwo.pdf) | [TeX](AnchoredRectangles/ThirtyTwo.tex) | [C++](AnchoredRectangles/ThirtyTwo.cpp) · [Mixed coefficients](AnchoredRectangles/check_forms.py) | [Run](AnchoredRectangles/ThirtyTwo.txt) · [Forms](AnchoredRectangles/forms.txt) |
| [Anchored rectangles on a lattice](AnchoredRectangles/Lattice/) | [PDF](AnchoredRectangles/Lattice/Lattice.pdf) | [TeX](AnchoredRectangles/Lattice/Lattice.tex) | [Forward](AnchoredRectangles/Lattice/Pivot.cpp) · [Backward](AnchoredRectangles/Lattice/CheckPivot.cpp) | [Forward](AnchoredRectangles/Lattice/pivot.txt) · [Backward](AnchoredRectangles/Lattice/back.txt) |
| [Cyclic bands and the diameters of order and chain polytopes](cyclic-bands/) | [PDF](cyclic-bands/CyclicBands.pdf) | [TeX](cyclic-bands/CyclicBands.tex) | [Lean](cyclic-bands/Bands.lean) · [Arithmetic](cyclic-bands/Arithmetic.lean) · [Python](cyclic-bands/check.py) · [Walks](cyclic-bands/walks.py) · [Reverse case](cyclic-bands/Reverse.py) | [Counts](cyclic-bands/check.txt) · [Walks](cyclic-bands/walks.txt) · [Reverse case](cyclic-bands/reverse.txt) |

**[Cyclic bands](cyclic-bands/).** Joining the ends of an eight-column band gives a connected 24-element poset with order diameter 8 and chain diameter 5. The ratio 8/5 exceeds 3/2, answering a question of [Dave Goel](https://hexagonmath.org/pdf/2611.00525v2). The supremum over all connected posets remains open.

*December 19, 2026. Anand Kulkarni initiated the investigation. OpenAI ChatGPT in Codex developed the proofs and code. Lean and Python checked the 17- and 24-element examples. The general proof is partially formalized. The note has not been peer reviewed.*

**[Lower-left anchored rectangles](AnchoredRectangles/).** Switching from staircase tiles to recursive strips raises the proposed general coverage guarantee from 40.2616% to 41.3767%. Separate calculations give at least 0.500001 for 32 points including the origin and more than half for arbitrary subsets containing the origin on grids with up to 35 intervals per side. The general half-area conjecture remains open here.

*December 19, 2026. Anand Kulkarni directed the project. OpenAI ChatGPT and Codex developed the arguments and code. The numerical checks are reproducible. The geometric reductions remain informal. No Lean verification or peer review is claimed.*

**[OEIS A401498](https://oeis.org/A401498).** Every intersection in Scott R. Shannon’s spiral construction is a transverse crossing of exactly two circles. Lean 4.37.0 verified the theorem for every nonzero real algebraic angular step. A separate exact check verifies the determinant identities and reproduces the first 100 terms.

**[OEIS A401600](https://oeis.org/A401600).** A bounded face has twelve sides at $n=349$, and at least four digons coexist at $n=1176$. The verifier certifies nine faces by interval arithmetic. The global maxima remain undetermined by these examples.

*December 16, 2026. OpenAI Codex developed and formalized the crossing proof, found the examples, and wrote both notes and Python verifiers. Both Python checks passed. The face-counting corollary and A401600 certificates remain outside the Lean proof. Neither note has been peer reviewed.*

**[Small second g-numbers](https://github.com/anandkulkarni/math/tree/main/g2-small).** For simplicial homology $(d-1)$-spheres on $n$ vertices, $d\ge4$, the July and August argument gives nonrevisiting paths for $g_2\le2$. The September argument gives diameter at most $2(n-d)$ for $g_2\le3$. GPT-5.6 Sol and GPT-6 Astra developed the respective proofs in OpenAI Codex.

**[The extension through five](https://github.com/anandkulkarni/math/tree/main/g2-five).** The proposed theorem gives nonrevisiting paths and the sharp diameter bound $n-d$ for $g_2\le5$. The proof uses edge contractions and stresses at nonadjacent vertices. The checker found nonrevisiting paths for all 951,504 ordered pairs of distinct facets in 994 labeled expansions.

*December 16, 2026. Anand Kulkarni directed the project. OpenAI Codex prepared the archival edition, developed the extension and wrote the checkers. Both checkers passed. The general proofs are analytic and await human review. Neither has been formally verified.*

**[An additive Hirsch bound](https://github.com/anandkulkarni/math/tree/main/additive-hirsch).** For simplicial homology $(d-1)$-spheres with $d\ge4$, the paper bounds the dual diameter by $n-d$ plus a quasipolynomial in $g_2$ alone, even after forbidding one facet. If the stronger Hirsch inequality with one forbidden facet fails for $g_2\le7$, a counterexample exists in rank at most 15 on at most 65 vertices. The exact case at seven remains open here.

*December 16, 2026. Anand Kulkarni directed the research. OpenAI Codex developed the proof and checks. Lean 4.19.0 verified the combinatorial and numerical arguments under explicit hypotheses. The geometric inputs remain in the written proof. Python checked 35 examples. The draft has not been peer reviewed.*

**[Two-neighborly simplicial 0/1-polytopes](https://github.com/anandkulkarni/math/tree/main/neighborly-cube).** A 10-dimensional simplicial binary polytope attains the maximum of 20 vertices with all 190 edges and no complementary pair. Examples in dimensions 10, 12, 13 and 15 combine by free sums to cover every dimension at least 32. This answers the existence part of [Kaibel and Pokutta’s question 2 in Section 5](https://arxiv.org/abs/2606.31640v2).

*December 16, 2026. Anand Kulkarni initiated the project. OpenAI Codex found the examples and developed the proof and code. Python regenerated the certificates with exact arithmetic. Lean 4.19.0 checked the finite data for all four examples. The geometric arguments remain outside Lean. The draft has not been peer reviewed.*

**[Cograph associahedra](cograph-diameter/).** A graph join adds at most twice the number of cross edges to the sum of the two diameters. Induction gives the sharp bound $2m$ for cographs with $m$ edges, answering [Question 1 of Cardinal, Pournin and Valencia-Pabon](https://arxiv.org/pdf/2106.16130#page=18).

*December 18, 2026. Anand Kulkarni directed the investigation. OpenAI ChatGPT in Codex developed the proof and code. Lean 4.19.0 checked the permutation argument and cotree induction. The passage to maximal tubings is proved in the paper. The preprint has not been peer reviewed.*


**[Pointihedron shortcuts](pointihedron/).** Two triangulations of a 348-gon are 382 flips apart. Allowing one fixed interior point reduces the distance to 381, including insertion and deletion. The saving grows without bound, contradicting [Conjecture 5.6 of Parlier and Pournin](https://arxiv.org/abs/1602.04576).

*December 18, 2026. Anand Kulkarni initiated the project. OpenAI ChatGPT in Codex developed the proof and code. Lean 4.19.0 verified the abstract ordinary ordered-ear lower bound. Exact replay checked six examples. The geometric reduction and marked-face proof remain outside Lean. The note has not been peer reviewed.*

### Minimum maximal polyomino packings

| Paper | Result | Text | Verification |
| --- | --- | --- | --- |
| [Minimum maximal packings of L polyominoes](clumsy-l/) | All arm lengths, with two thresholds and at most four copies. | [PDF](clumsy-l/LClumsyPacking.pdf) · [TeX](clumsy-l/LClumsyPacking.tex) | [Lean (partial)](clumsy-l/LClumsyPacking.lean) · [Python](clumsy-l/verify.py) · [Checks](clumsy-l/checks.txt) |
| [Minimum maximal packings of symmetric T polyominoes](clumsy-t/) | Two ranges of stem lengths admit two copies, separated for crossbars of at least five cells. | [PDF](clumsy-t/TClumsyPacking.pdf) · [TeX](clumsy-t/TClumsyPacking.tex) | [Lean (partial)](clumsy-t/TClumsyPacking.lean) · [Python](clumsy-t/verify.py) · [Checks](clumsy-t/checks.txt) |

*31 December 2026. Anand Kulkarni directed the research. OpenAI ChatGPT in Codex developed the proofs and code. Lean 4.19.0 checked parameter coverage and seven boards. Python verified the symbolic certificates and 80 finite boards. These preprints have not been peer reviewed.*

## Graph theory

| Result | Paper | Source | Verification | Data |
| --- | --- | --- | --- | --- |
| [The missing arc in the Wang–Tian problem](wang-tian-four/) | [PDF](wang-tian-four/note.pdf) | [TeX](wang-tian-four/note.tex) | [Lean (partial)](wang-tian-four/Counts.lean) · [Python](wang-tian-four/check.py) | None |
| [A hypercube test for ultra NT-balance](nt-balance/) | [PDF](nt-balance/NTBalance.pdf) | [TeX](nt-balance/NTBalance.tex) | [Lean](nt-balance/NTBalance.lean) · [Python](nt-balance/verify_tang.py) | None |
| [Extremal maximal matchings in hexagonal chains](chain-matchings/) | [PDF](chain-matchings/Chain-Matchings.pdf) | [TeX](chain-matchings/Chain-Matchings.tex) | [Lean (partial)](chain-matchings/Chains.lean) · [Python](chain-matchings/verify.py) | [Counts](chain-matchings/checks.txt) |

For every order at least eight, the maximum arc count without a 4-strongly connected subdigraph falls one short of Wang and Tian’s prediction exactly when the order is not divisible by three.

*December 18, 2026. Anand Kulkarni initiated the project. OpenAI ChatGPT developed the proof and checks. Lean 4.19.0 verified the counting lemmas. Python checked the seven-vertex equality case. The graph argument remains informal and the note has not been peer reviewed.*


**[Ultra NT-balance](nt-balance/).** For a connected graph of diameter $D$, ordinary NT-balance of its Cartesian product with a hypercube of dimension $\max(0,D-3)$ is equivalent to ultra NT-balance of the original graph. The two properties coincide through diameter three. [Luke Michael Ayre’s example](https://github.com/LuminaBench/solved-conjectures/blob/44e0407f07d250ee82c6bd9a2bf503223c9ff0b0/solves/nt-distance-balance/paper.tex) shows the bound is sharp.

*December 30, 2026. Anand Kulkarni directed the project. OpenAI ChatGPT developed the proof and checks. Lean 4.19.0 verified the theorem and sharpness. Python independently checked the graph. This note has not been peer reviewed.*

**[Hexagonal chains](chain-matchings/).** Helicenes minimize the number of maximal matchings in both benzenoid and phenylene chains. Došlić and Short recorded the four-ring benzenoid tie. The straight phenylene chain first loses at 16 hexagons. Turning left at hexagons 4, 7, 10 and 13 and going straight elsewhere beats it at every length from 16 onward.

*December 31, 2026. Anand Kulkarni directed the investigation. OpenAI ChatGPT in Codex developed the proofs and code. Lean 4.19.0 verified the recurrence inequalities. Python checked all 7,174,449 words from 4 through 16 hexagons for the phenylene maximum. The paper proves the graph correspondence and equality cases. This preprint has not been peer reviewed.*

### Domination, resistance and matching energy

| Paper | Result | Text | Verification |
| --- | --- | --- | --- |
| [A boundary correction for domination in benzenoids](benzenoid-boundary/) | Sharp boundary matching bound and the edge–face corollary. Priority for the corollary remains uncertain. | [PDF](benzenoid-boundary/BenzenoidBoundary.pdf) · [TeX](benzenoid-boundary/BenzenoidBoundary.tex) | [Lean (partial)](benzenoid-boundary/BenzenoidBoundary.lean) · [Python](benzenoid-boundary/verify.py) · [Checks](benzenoid-boundary/checks.txt) |
| [An unbounded domination gap in hexagonal chains](hexagonal-gap/) | Eight-cell windows have zero gap while the full chain has gap r. | [PDF](hexagonal-gap/HexagonalGap.pdf) · [TeX](hexagonal-gap/HexagonalGap.tex) | [Lean (partial)](hexagonal-gap/HexagonalGap.lean) · [Python](hexagonal-gap/verify.py) · [Checks](hexagonal-gap/checks.txt) |
| [Comparing two degree–Kirchhoff lower bounds](kirchhoff-bounds/) | The Palacios comparison and the sharp limiting gain ratio 15/56. | [PDF](kirchhoff-bounds/KirchhoffBounds.pdf) · [TeX](kirchhoff-bounds/KirchhoffBounds.tex) | [Lean (partial)](kirchhoff-bounds/KirchhoffBounds.lean) · [Python](kirchhoff-bounds/verify.py) · [Checks](kirchhoff-bounds/checks.txt) |
| [The first matching energies of odd unicyclic graphs](matching-energy/) | Initial ranking for odd order and odd girth, with exact integral estimates. | [PDF](matching-energy/MatchingEnergy.pdf) · [TeX](matching-energy/MatchingEnergy.tex) | [Lean (partial)](matching-energy/MatchingEnergy.lean) · [Python](matching-energy/verify.py) · [Graphs](matching-energy/graphs.py) · [Checks](matching-energy/checks.txt) |

*31 December 2026. Anand Kulkarni directed the research. OpenAI ChatGPT in Codex developed the proofs and code. Lean 4.19.0 checked local and algebraic lemmas, the chain recurrence for all lengths and the matching-energy certificates. Independent Python checks passed. These preprints have not been peer reviewed.*

## Enumerative combinatorics

| Result | Paper | Source | Verification | Data |
| --- | --- | --- | --- | --- |
| [Two cuts for a double-folded ring](wrapping-codes/) | [PDF](wrapping-codes/wrapping.pdf) | [TeX](wrapping-codes/wrapping.tex) | [Lean (partial)](wrapping-codes/Cuts.lean) · [Python](wrapping-codes/wrapping.py) | Generated in script |

Exactly two starting positions in a shuffled tree degree sequence give valid wrapping codes. This cycle lemma argument recovers the known plane-tree count conjectured for polymers in [Eq. (18)](https://arxiv.org/abs/2512.18070) and gives a rejection-free uniform sampler.

*December 18, 2026. Anand Kulkarni directed the project. OpenAI ChatGPT in Codex developed the exposition and code. Lean 4.19.0 verified the two-cut lemma. Python checked all 1,830,270 input words through size 13. The counting and sampling arguments remain informal. The note has not been peer reviewed.*

**[Sampling weighted tree degrees without a quadratic table](weighted-tree-degrees/)** · [PDF](weighted-tree-degrees/degrees.pdf) · [TeX](weighted-tree-degrees/degrees.tex) · [Lean (partial)](weighted-tree-degrees/Split.lean) · [Python](weighted-tree-degrees/tree_sampler.py)

A balanced recursion samples the weighted degrees needed before the wrapping step. Sharing coefficient rows gives $O(N\log^2 N)$ setup with FFT multiplication and $O(N\log N)$ arithmetic operations per draw. The exact rational implementation uses Karatsuba multiplication.

*December 23, 2026. Anand Kulkarni directed the investigation. OpenAI ChatGPT in Codex developed the argument and code. Lean 4.19.0 checked the cancellation identity. Python checked 2,321 labelled probabilities exactly. The complexity analysis remains informal. The note has not been peer reviewed.*

### Nonnesting double words

| Paper | Result | Text | Verification |
| --- | --- | --- | --- |
| [Closing schedules for three forbidden patterns](closing-schedules/) | A quadratic count for avoiding 1123, 2113 and 2311. | [PDF](closing-schedules/ClosingSchedules.pdf) · [TeX](closing-schedules/ClosingSchedules.tex) | [Lean (partial)](closing-schedules/ClosingSchedules.lean) · [Python](closing-schedules/verify.py) · [Checks](closing-schedules/checks.txt) |
| [Two enumerations by the extreme letter](extreme-letters/) | Catalan generating functions for two four-pattern classes. | [PDF](extreme-letters/ExtremeLetters.pdf) · [TeX](extreme-letters/ExtremeLetters.tex) | [Lean (partial)](extreme-letters/ExtremeLetters.lean) · [Python](extreme-letters/verify.py) · [Checks](extreme-letters/checks.txt) |
| [From nonnesting words to consecutive triples](consecutive-triples/) | A component formula for 16 sets containing 1231 and 3213. | [PDF](consecutive-triples/ConsecutiveTriples.pdf) · [TeX](consecutive-triples/ConsecutiveTriples.tex) | [Lean (partial)](consecutive-triples/ConsecutiveTriples.lean) · [Python](consecutive-triples/verify.py) · [Checks](consecutive-triples/checks.txt) |
| [A schedule-preserving bijection for double words](block-bijection/) | A bijection preserving every opening and closing, with a third class separating at six. | [PDF](block-bijection/BlockBijection.pdf) · [TeX](block-bijection/BlockBijection.tex) | [Lean (partial)](block-bijection/BlockBijection.lean) · [Python](block-bijection/verify.py) · [Checks](block-bijection/checks.txt) |

*31 December 2026. Anand Kulkarni directed the research. OpenAI ChatGPT in Codex developed the proofs and code. The questions come from Luo’s 2024 thesis. Lean 4.19.0 checked occurrence tests and finite enumerations. The general combinatorial proofs are in the papers. Python checked the decompositions and counts. These preprints have not been peer reviewed.*
