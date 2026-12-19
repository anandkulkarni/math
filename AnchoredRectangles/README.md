# Lower-left anchored rectangles

Anand Kulkarni · December 18 and 19, 2026 · Research drafts developed with OpenAI ChatGPT and Codex

Let a finite set of points in the closed unit square include the origin. Place an axis-parallel rectangle at each point, using that point as its lower-left corner. Each rectangle must lie inside the square. The interiors must be pairwise disjoint and contain no input points. Zero areas are allowed.

**Can one always cover half the square?** The general conjecture remains open here. The [main paper](StripSwitch/StripSwitch.pdf) proposes a **41.3767%** guarantee for every finite input. Separate computer-assisted arguments reach half coverage for up to 32 points and for all subsets of certain grids.

## December 19 papers

| Result | Paper | Source | Checks | Output |
| --- | --- | --- | --- | --- |
| [41.3767% by switching to strips](StripSwitch/) | [PDF](StripSwitch/StripSwitch.pdf) | [TeX](StripSwitch/StripSwitch.tex) | [Arithmetic](StripSwitch/switchcheck.py) · [Packing](StripSwitch/packing.py) | [Checks](StripSwitch/checks.txt) · [Tests](StripSwitch/packing.txt) |
| [41.3680% with the original tiling](StripSwitch/companion/) | [PDF](StripSwitch/companion/TwoArms.pdf) | [TeX](StripSwitch/companion/TwoArms.tex) | [Arithmetic](StripSwitch/companion/armscheck.py) | [Checks](StripSwitch/companion/checks.txt) |
| [Limits of weighted tower estimates](StripSwitch/companion/) | [PDF](StripSwitch/companion/Limits.pdf) | [TeX](StripSwitch/companion/Limits.tex) | [Upper bounds](StripSwitch/companion/limits.py) · [Lower bound](StripSwitch/companion/uniform.py) | [Bounds](StripSwitch/companion/bounds.txt) · [Checks](StripSwitch/companion/uniform.txt) |
| [Through 32 points](ThirtyTwo.md) | [PDF](ThirtyTwo.pdf) | [TeX](ThirtyTwo.tex) | [C++](ThirtyTwo.cpp) · [Mixed coefficients](check_forms.py) | [Run](ThirtyTwo.txt) · [Forms](forms.txt) |
| [Lattices through 35 intervals](Lattice/) | [PDF](Lattice/Lattice.pdf) | [TeX](Lattice/Lattice.tex) | [Forward](Lattice/Pivot.cpp) · [Backward](Lattice/CheckPivot.cpp) | [Forward](Lattice/pivot.txt) · [Backward](Lattice/back.txt) |

### Why change the packing?

[Damerius, Kaaser, Kling and Schneider](https://arxiv.org/abs/2102.08181) proved a 39% guarantee for TilePacking. The new argument first tries to fit a large rectangle into each staircase tile. When the local estimate fails, the offending staircase must extend along both axes in two narrow arms. The construction uses that geometry to pack strips outside an upper-right box and recurse in smaller boxes. This lets the argument exceed the limit calculated for the companion proof with fixed coefficients.

### Two finite results

The [32-point calculation](ThirtyTwo.md) bounds the area below by $0.500001$ at 32 points, counting the origin. It combines two partitions of the same set and tracks which records their child boxes share. It uses the earlier reductions and bounds in [SharpFifteen](SharpFifteen.md), [TwentyNine](TwentyNine.md), [Thirty](Thirty.md) and [ThirtyOne](ThirtyOne.md). The sharp value at 32 remains undetermined here.

The [grid calculation](Lattice/) allows any subset of $\{0,\ldots,n\}^2$ containing the origin and restricts the other corners to the same grid. The proposed worst-case area is exactly $n(n+1)/2$ through $n=23$. The guarantee stays strictly above half through $n=35$, where it gives 616 of 1,225 cells.

## Reproduce the checks

Run these commands from this directory. The release checks used Python 3.13.6, Apple Clang 21 with C++17 and 128-bit integers, and Bun 1.3.10. The main Python checks use the standard library. The C++ calculations may take several minutes.

~~~sh
sh verify-packing.sh
sh verify.sh
python3 check_forms.py | diff -u forms.txt -
bun constants.js
~~~

- [verify-packing.sh](verify-packing.sh) compares the arithmetic certificates, construction tests and both grid calculations with the supplied logs. Expect `Packing and lattice checks matched.`
- [verify.sh](verify.sh) recompiles each top-level C++ calculation and compares the complete output with its text file. Expect `All compiled checks matched.` The final guarantee in [ThirtyTwo.txt](ThirtyTwo.txt) is `50000100` in units of $10^{-8}$.
- [check_forms.py](check_forms.py) checks the mixed coefficients in the 32-point argument. The comparison should produce no differences.
- [constants.js](constants.js) checks 31 rational inequalities in the December 18 argument.

Build each paper from its own directory with Tectonic and Latin Modern fonts. These commands start here.

~~~sh
tectonic ThirtyTwo.tex
(cd StripSwitch && tectonic StripSwitch.tex)
(cd StripSwitch/companion && tectonic TwoArms.tex && tectonic Limits.tex)
(cd Lattice && tectonic Lattice.tex)
~~~

## December 18 notes

- [Crowns](Crowns.md) and [grouped towers](Grouped.md) give the earlier 40.2616% estimate.
- [Recursive families](Recursive.md) include every union of two increasing chains. See [width two](WidthTwo.md) and [its stronger bound](WidthTwoSharp.md).
- The sharp bounds progress through [12](SharpTwelve.md), [13](SharpThirteen.md), [14](SharpFourteen.md) and [15 points](SharpFifteen.md). See also [two directions](TwoDirections.md), [29](TwentyNine.md), [30](Thirty.md) and [31 points](ThirtyOne.md).
- [Strip partitions](Strips.md) gives 55 points on which both natural partitions fall short, although another packing covers more than 59.76%. Further notes cover the [antichain core](AntichainCore.md), [weighted mountains](WeightedMountain.md) and a [barrier for weighted estimates](WeightedBarrier.md).

## Verification status

Anand Kulkarni directed the project. OpenAI ChatGPT and Codex developed the arguments, notes and code. The exact calculations check numerical steps after the geometric reductions. The construction tests cover only the stated inputs. A full Lean proof would also need the geometric decompositions, continuous inequalities, limiting arguments and induction relating the programs to the packings. Those steps remain informal. These drafts have not been peer reviewed. No priority claim is made.
