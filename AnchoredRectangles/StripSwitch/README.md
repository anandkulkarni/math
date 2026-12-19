# A 41.3767% bound for lower-left anchored rectangles

[Paper](StripSwitch.pdf) · [LaTeX](StripSwitch.tex) · [Construction](packing.py) · [Arithmetic checker](switchcheck.py) · [Project index](../)

December 19, 2026. Anand Kulkarni directed the project. OpenAI ChatGPT and Codex developed the arguments, text and code.

For any finite set in the closed unit square containing the origin, the paper proposes a packing covering more than 41.3767% of the square. Rectangles lie in the square, have the prescribed lower-left corners and have disjoint interiors free of input points. Zero areas are allowed.

We start with the staircase tiles of [Damerius, Kaaser, Kling and Schneider](https://doi.org/10.4230/LIPIcs.ICALP.2021.61). A lower charge near the axes improves the overall estimate but can leave a deficit on an individual tile. Sections 13 to 17 show that such a tile has two long, narrow arms. Sections 18 to 20 use its location to replace the tiling with strips and recursive subproblems. Section 24 illustrates a failure of the local estimate. Section 25 explains the implementation.

The [companion papers](companion/) analyze the original packing and limits of the weighted estimates. The general half-area conjecture remains open here.

## Run the construction

Keep [examples.py](examples.py) beside [packing.py](packing.py). Supply distinct pairs including the origin as a JSON array. Coordinates may be integers, terminating decimals or rational strings.

~~~sh
echo '[[0,0],["1/4","1/4"],["1/2","1/2"]]' | python3 packing.py
~~~

The output gives the exact area and the rectangles in input order, each as `[left, bottom, right, top]`. The function `packing.solve(points)` checks each solution with rational arithmetic, including all pairs of rectangles. The implementation targets 0.41376702, slightly below the closed-form bound.

## Reproduce the paper

The release used Tectonic 0.17.0 with Latin Modern and Python 3.13.6. Run these commands here.

~~~sh
tectonic StripSwitch.tex
python3 switchcheck.py
python3 examples.py 25000
python3 test_packing.py
python3 grid4.py
~~~

| Check | Expected result |
| --- | --- |
| [Numerical reductions](switchcheck.py) | [130 scalar tests and 24,840 polynomial coefficients](checks.txt) |
| [Constructed examples](examples.py) | [18,190 switches including 8,686 with multiple boxes](examples.txt) |
| [Packing software](test_packing.py) | [256 grid inputs, 1,500 random inputs and 500 forced switches](packing.txt) |
| [All origin-containing subsets of a four-by-four grid](grid4.py) | [32,768 inputs with minimum area 2/3](grid4.txt) |

Run `sh ../verify-packing.sh` to compare the logs automatically. An optional cross-check, `python3 algebra.py`, uses SymPy 1.14.0 to verify [25 algebraic identities](algebra.txt) in [the reductions](algebra.py).

The published versions of this paper and [TwoArms](companion/TwoArms.pdf) make the curvature bound explicit in Section 12 and handle a possibly negative term using the positive part in Section 14. The numerical bounds are unchanged. The checks cover the stated calculations and inputs. The geometric reductions, calculus and induction remain informal. No Lean verification or peer review is claimed.
