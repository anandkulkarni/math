# An unbounded domination gap in hexagonal chains

31 December 2026 · [Paper](HexagonalGap.pdf) · [LaTeX](HexagonalGap.tex) · [Lean (partial)](HexagonalGap.lean) · [Python](verify.py) · [Expected output](checks.txt)

For every $r\ge1$ a chain of $18r+2$ cells avoids all three proposed obstructions and has domination number $21r+3$ and independent domination number $22r+3$. Every eight-cell window has both numbers equal to 10. A nine-cell prefix already gives 11 and 12.

## Proof outline

Seven states record the two vertices of a shared edge. Repeating a nine-turn word twice shifts the costs by different constants for the two minimizations.

## Prior work and scope

[Almalki and Kaemawichanurat (2022), Figure 30 and Conjecture 2](https://doi.org/10.3390/math10010067) specify the forbidden systems. The construction disproves their implication even for ordinary subgraph avoidance.

## Reproduction

Run these commands in this folder with [Lean 4.19.0](lean-toolchain) and Python 3.10 or newer. Only the standard libraries are required. No Mathlib dependency is used. Leave Python assertions enabled.

~~~
lean -DwarningAsError=true HexagonalGap.lean
python3 -B verify.py
~~~

**Lean.** The theorem table checks the costs, windows and prefix. The theorem gap proves both transfer outputs for every positive r by induction. The paper proves that the recurrence models the graphs and excludes the forbidden subgraphs. The finite computations using native_decide rely on the Lean compiler through Lean.ofReduceBool. Compare the [axiom reports](lean-output.txt).

**Python.** Optimizes directly in honeycomb coordinates. Tests nine offsets, the prefix and one to four periods. The final row gives 45 and 47 for 38 cells. Compare the [recorded output](checks.txt).

## Build

The self-contained source uses standard fonts by default. Run the following command with Tectonic.

~~~
tectonic HexagonalGap.tex
~~~

The posted PDF was built with Tectonic 0.17.0 and Times New Roman. For that typography on macOS, run these commands in a clean copy with the font installed.

~~~
printf '%s\n' '\def\UseLocalFonts{1}\input{HexagonalGap.tex}' > local.tex
tectonic local.tex
~~~

The second command produces local.pdf. The release build used a populated cache with the --only-cached option.

Anand Kulkarni directed the investigation. OpenAI ChatGPT in Codex developed the argument, wrote the code and prepared the note. This preprint has not been peer reviewed.
