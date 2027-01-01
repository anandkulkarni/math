# Closing schedules for three forbidden patterns

31 December 2026 · [Paper](ClosingSchedules.pdf) · [LaTeX](ClosingSchedules.tex) · [Lean (partial)](ClosingSchedules.lean) · [Python](verify.py) · [Expected output](checks.txt)

The number of nonnesting double words on $[n]$ avoiding 1123, 2113 and 2311 is $(n^2+11n-20)/2$ for $n\ge3$. At eight letters there are 66 words, compared with 64 from the logarithmic proposal.

## Proof outline

The position of 1 determines the opening permutation. Counting the openings preceding each closing gives a small list of possibilities on either side of 1.

## Prior work and scope

[Luo (2024), Table 3](https://math.dartmouth.edu/theses/undergrad/2024/Luo-thesis.pdf) proposed the enumeration. These entries were omitted from [Elizalde and Luo (2025), Table 4](https://arxiv.org/abs/2412.00336). We credit their opening-order observations and make no claim to have first detected numerical discrepancies.

## Reproduction

Run these commands in this folder with [Lean 4.19.0](lean-toolchain) and Python 3.10 or newer. Only the standard libraries are required. No Mathlib dependency is used. Leave Python assertions enabled.

~~~
lean -DwarningAsError=true ClosingSchedules.lean
python3 -B verify.py
~~~

**Lean.** The occurrence test is proved for arbitrary pairs of positions. The theorem sum_formula proves the all-order arithmetic for the sum of the schedule counts. The direct enumeration agrees with the polynomial through eight letters. The combinatorial characterization is proved in the paper. The finite computations using native_decide rely on the Lean compiler through Lean.ofReduceBool. Compare the [axiom reports](lean-output.txt).

**Python.** Enumerates by inserting a new maximum and checks the schedule description and counts through eight letters. The final two counts are 53 and 66. Compare the [recorded output](checks.txt).

## Build

The self-contained source uses standard fonts by default. Run the following command with Tectonic.

~~~
tectonic ClosingSchedules.tex
~~~

The posted PDF was built with Tectonic 0.17.0 and Times New Roman. For that typography on macOS, run these commands in a clean copy with the font installed.

~~~
printf '%s\n' '\def\UseLocalFonts{1}\input{ClosingSchedules.tex}' > local.tex
tectonic local.tex
~~~

The second command produces local.pdf. The release build used a populated cache with the --only-cached option.

Anand Kulkarni directed the investigation. OpenAI ChatGPT in Codex developed the argument, wrote the code and prepared the note. This preprint has not been peer reviewed.
