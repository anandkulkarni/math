# Cyclic bands and the diameters of order and chain polytopes

[Paper (PDF)](CyclicBands.pdf) · [LaTeX source](CyclicBands.tex) · [Python checks](check.py) · [Lean checks](Bands.lean)

Can the order polytope of a connected poset have graph diameter more than 3/2 times that of its chain polytope? **Yes.** Joining the ends of an eight-column band gives a 24-element poset with diameters **8 and 5**. This answers the question on page 2 of [Dave Goel's manuscript](https://hexagonmath.org/pdf/2611.00525v2) and raises the lower bound in Question 14.2 to **8/5**. The supremum over all connected posets remains open.

## Construction and proof

Take three rows of $k$ points with indices modulo $k$. For each $i$ impose $a_i < b_i < c_i$ and $a_i < b_{i+1} < c_i$. The [diagram](cycle.pdf) shows the case $k=8$. For $k\ge 6$ the two diameters are

$$D_{\mathcal O}=2\lfloor k/2\rfloor,\qquad D_{\mathcal C}=\lfloor(2k+1)/3\rfloor.$$

The paper treats every $k\ge 3$. Alternating weights on the middle row give the order lower bound. For the chain lower bound, repeat each antichain along a long straight band. A single move around the ring splits into at most $t+1$ moves on $t$ copies. Applying Goel's straight-band bound and letting $t$ grow gives the required inequality. The maximum ratio within this family occurs only at $k=8$.

Two more connected posets answer the minimality questions on page 3 of Goel's manuscript. The [17-point example](trim.pdf) has diameters (7, 5), improving on 21 points. The 49-point example has diameters (2, 4), improving on 53. Whether these examples are smallest remains open here.

## Reproduction

Run the following commands from this directory. The checks use only the Python standard library (tested with 3.13.6) and Lean 4.19.0 without Mathlib. The paper builds with Tectonic 0.17.0 and the two included figures. To regenerate the figures, run `python3 figures.py` with ReportLab installed.

```sh
python3 check.py
python3 walks.py
python3 Reverse.py
lean Arithmetic.lean
lean Bands.lean
tectonic CyclicBands.tex
```

| Poset | Vertices per graph | Edges per graph | Order diameter | Chain diameter |
| --- | ---: | ---: | ---: | ---: |
| 17 points | 972 | 13,698 | 7 | 5 |
| 24 points | 6,562 | 368,153 | 8 | 5 |

- [check.py](check.py) builds both graphs and computes all eccentricities. See the [counts](check.txt).
- [walks.py](walks.py) checks the six walks covering all 256 middle-row assignments up to symmetry and four local walks. See the [18 classes and results](walks.txt).
- [Reverse.py](Reverse.py) enumerates 249,284 antichains for the 49-point example, checks the two endpoint neighborhoods and groups mixed ideal pairs by incidence. See the [output](reverse.txt).
- [Bands.lean](Bands.lean) verifies the table for a separate graph implementation using `native_decide`, which trusts the compiler. See the [axiom report](lean.txt).
- [Arithmetic.lean](Arithmetic.lean) proves the numerical deductions from the walk bounds and the ratio bound for $k\ge 6$. See the [axiom report](arithmetic.txt).

The correspondence between polytopes and the encoded graphs, the general combinatorial proof and the 49-point argument remain outside Lean.

*December 19, 2026. Anand Kulkarni initiated the investigation. OpenAI ChatGPT in Codex developed the proofs, wrote the note and generated the code. This research note has not been peer reviewed.*
