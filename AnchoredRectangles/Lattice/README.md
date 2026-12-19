# Anchored rectangles on a lattice

[Paper](Lattice.pdf) · [LaTeX](Lattice.tex) · [Forward computation](Pivot.cpp) · [Backward computation](CheckPivot.cpp) · [Project index](../)

December 19, 2026. Anand Kulkarni directed the project. OpenAI ChatGPT and Codex developed the arguments, text and code.

Take any subset of $\{0,\ldots,n\}^2$ containing the origin. Give each point an axis-parallel rectangle inside the square with that point as lower-left corner and the opposite corner on the grid. The interiors must be disjoint and free of input points. Zero areas are allowed.

The proposed worst-case area is exactly $n(n+1)/2$ for $1\le n\le23$. The diagonal example attains this value. The lower bound stays strictly above half through $n=35$, where the recurrence gives 616 of 1,225 cells. Here $n$ counts intervals per side. At $n=36$ the recurrence gives 646 of 1,296 cells, leaving the half-area question undecided.

## Argument

Choose a coordinatewise minimal nonorigin point as the central record. Use vertical strips to its left, horizontal strips below it and a full box to its northeast. Recurse in the smaller boxes. For each record sequence, maximize over the central record before minimizing over sequences. The paper derives an integer recurrence that implements this order of choices.

## Reproduction

Run these commands here with Tectonic 0.17.0, Latin Modern and a C++17 compiler. The release used Apple Clang 21.

~~~sh
tectonic Lattice.tex
clang++ -std=c++17 -O3 Pivot.cpp -o forward
clang++ -std=c++17 -O3 CheckPivot.cpp -o backward
./forward 42 | diff -u pivot.txt -
./backward | diff -u back.txt -
head -n 35 pivot.txt | diff -u back.txt -
~~~

Expect no differences. The columns in the [forward](pivot.txt) and [backward](back.txt) logs are $n$, the area guaranteed by the recurrence, the diagonal bound and twice the excess above half. The two implementations agree through 35. Both depend on the same geometric reduction. Its correctness still requires mathematical review. The proof has not been verified in Lean or peer reviewed.
