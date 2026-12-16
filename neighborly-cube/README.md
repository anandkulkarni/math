# Two-neighborly simplicial 0/1-polytopes with 2d vertices

[Paper](NeighborlyCube.pdf) · [LaTeX](NeighborlyCube.tex) · [Python verifier](verify_cube.py) · [Lean checker](VerifyCube.lean) · [Dimension 10 data](ExtraData.lean) · [Dimensions 12, 13 and 15 data](CubeData.lean)

**December 16, 2026.** A simplicial polytope in the binary $d$-cube can have at most $2d$ vertices. Can it attain that bound while every pair of vertices forms an edge? This note answers the existence part of [Kaibel and Pokutta, Section 5, question 2](https://arxiv.org/abs/2606.31640v2) in the affirmative.

## Result

For every positive $d=10a+12b+13c+15e$ with nonnegative integer coefficients, there is a full-dimensional simplicial 0/1-polytope with $2d$ vertices and no complementary pair. This includes dimension 10 and every $d \ge 32$. Every two vertices agree in at least one coordinate, so they belong to a common simplex face and span an edge.

The construction also realizes each number of complementary pairs from zero through $d-32$ when $d \ge 32$. The note gives a lower bound on the number of distinct examples up to cube symmetries.

## Proof outline

1. Generate four vertex sets by cyclic shifts of the binary words in the paper. In dimension 10 rotate the two five-bit halves together. In the other dimensions rotate the whole word.
2. Exhibit supporting inequalities with exactly $d$ tight vertices each. Every one-vertex deletion belongs to two distinct tight sets. The second supporting plane separates the deleted vertex from the affine span of the rest, proving affine independence. The resulting simplex facets exhaust the boundary by connectivity of the facet graph.
3. Center the examples at the origin and take free sums in disjoint coordinate blocks. A facet contains at most the dimension of each block in vertices from that block, so every facet is a simplex. An invertible matrix whose rows select one signed coordinate from each block gives a binary realization after rescaling.
4. The four dimensions generate 32 through 41 by addition. Adding tens covers all larger dimensions.

## Verification

From this directory run the two independent checks. The Python script requires Python 3.10 or later and the standard library. The Lean checker uses Lean 4.19.0 and its standard library. No mathlib installation is needed.

```sh
python3 verify_cube.py
lean "$PWD/VerifyCube.lean"
```

Python 3.13.6 reproduced the following counts using exact rational arithmetic. All four cases report zero antipodal pairs.

| Dimension | Vertices | Edges | Facets | Ridges | Certificate rows |
|---:|---:|---:|---:|---:|---:|
| 10 | 20 | 190 | 1,119 | 5,595 | 1,119 |
| 12 | 24 | 276 | 4,576 | 27,456 | 392 |
| 13 | 26 | 325 | 10,064 | 65,416 | 776 |
| 15 | 30 | 435 | 42,428 | 318,210 | 2,836 |

Python reconstructs the facet lists by crossing ridges from a coordinate facet. It checks the supporting inequalities, uniqueness of each neighboring facet, ridge multiplicity and pair coverage. To regenerate the data in a fresh directory and compare the files byte for byte, run

```sh
verifydir=$(mktemp -d)
cp verify_cube.py "$verifydir/"
(cd "$verifydir" && python3 verify_cube.py --lean-data)
cmp CubeData.lean "$verifydir/CubeData.lean"
cmp ExtraData.lean "$verifydir/ExtraData.lean"
```

Lean loads both data files as text. Each entry contains a bit mask of tight vertex indices and an integer array of coefficients followed by the right-hand side of a supporting inequality. Vertex indices start at zero in seed order, then ascending shift order. Dimension 10 lists every facet. The other dimensions use one representative per cyclic orbit. The checker expands the orbits and deduplicates tight sets.

The four theorems `CubeCheck.certificate10`, `certificate12`, `certificate13` and `certificate15` prove that the Boolean checks on the specified inputs return true. They check distinct binary vertices, coordinate balance, absence of complements, supporting inequalities, tight-set sizes and counts, multiplicity two for every one-vertex deletion, and coverage of all pairs. The [axiom report](lean-log.txt) lists `propext`, `Lean.ofReduceBool` and `Quot.sound` for each theorem. The use of `native_decide` trusts Lean's native compiler.

**Scope.** The Lean statements concern the finite data. The passage from those data to a complete facet list uses convex duality and connectivity. Those geometric arguments, the free-sum construction and the counting bound are given in the paper and remain outside the formalization.

## Build and sources

Build the two-page PDF with `tectonic NeighborlyCube.tex`. The publication build used Tectonic 0.17.0. The source uses default TeX fonts on a full installation, with a Times New Roman and Courier New fallback for minimal XeTeX installations missing Latin Modern Bold.

Volker Kaibel and Sebastian Pokutta, [A Counterexample to Ziegler’s Cross-Polytope Conjecture for Simplicial 0/1-Polytopes](https://arxiv.org/abs/2606.31640v2), 2026, Theorem 4.3 and Section 5. Their classification through dimension 7 and the dimension-10 construction here leave 8, 9 and 10 as possibilities for the minimum. This note does not determine all possible counts of complementary pairs.

## Contributions and review

Anand Kulkarni initiated the project. OpenAI Codex selected the question, found the configurations, developed the proof, wrote the paper and verification code, and ran the checks. The draft awaits independent human review and has not been peer reviewed. No priority claim is made.
