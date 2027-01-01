# A schedule-preserving bijection for double words

31 December 2026 · [Paper](BlockBijection.pdf) · [LaTeX](BlockBijection.tex) · [Lean (partial)](BlockBijection.lean) · [Python](verify.py) · [Expected output](checks.txt)

The pattern pairs {1123, 1322} and {1322, 2113} give equal counts for every fixed opening and closing schedule. Both have 2,047 avoiders at six letters. The third pair {1132, 3112} has 2,044 there. Its general enumeration remains outside this result.

## Proof outline

Split the opening permutation into blocks whose alphabets decrease from left to right. Changing the order within each block leaves the forbidden closing positions unchanged. A height variable gives the common generating function.

## Prior work and scope

[Luo (2024), Table 3](https://math.dartmouth.edu/theses/undergrad/2024/Luo-thesis.pdf) proposed the enumeration. These entries were omitted from [Elizalde and Luo (2025), Table 4](https://arxiv.org/abs/2412.00336). We credit their opening-order observations and make no claim to have first detected numerical discrepancies.

## Reproduction

Run these commands in this folder with [Lean 4.19.0](lean-toolchain) and Python 3.10 or newer. Only the standard libraries are required. No Mathlib dependency is used. Leave Python assertions enabled.

~~~
lean -DwarningAsError=true BlockBijection.lean
python3 -B verify.py
~~~

**Lean.** The occurrence test is proved for arbitrary pairs of positions. Checks equality of the schedule distributions through seven letters and the separation at six. The bijection and generating function for all lengths are proved in the paper. The finite computations using native_decide rely on the Lean compiler through Lean.ofReduceBool. Compare the [axiom reports](lean-output.txt).

**Python.** Checks both directions of the map and both projections against independently generated avoider sets through seven letters. Checks the distinct count for the third pair through six. Compare the [recorded output](checks.txt).

## Build

The self-contained source uses standard fonts by default. Run the following command with Tectonic.

~~~
tectonic BlockBijection.tex
~~~

The posted PDF was built with Tectonic 0.17.0 and Times New Roman. For that typography on macOS, run these commands in a clean copy with the font installed.

~~~
printf '%s\n' '\def\UseLocalFonts{1}\input{BlockBijection.tex}' > local.tex
tectonic local.tex
~~~

The second command produces local.pdf. The release build used a populated cache with the --only-cached option.

Anand Kulkarni directed the investigation. OpenAI ChatGPT in Codex developed the argument, wrote the code and prepared the note. This preprint has not been peer reviewed.
