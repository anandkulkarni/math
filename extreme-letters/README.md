# Two enumerations by the extreme letter

31 December 2026 · [Paper](ExtremeLetters.pdf) · [LaTeX](ExtremeLetters.tex) · [Lean (partial)](ExtremeLetters.lean) · [Python](verify.py) · [Expected output](checks.txt)

For the restrictions {1231, 1213, 2132, 2231} and {1312, 2132, 2213, 3231} the ordinary generating functions are $(1-K)/(1-2K)$ and $(1+z^2C)/(1-K)$, respectively, with $C=1+zC^2$ and $K=z(1+z)C$.

## Proof outline

Splitting at the maximum in the first class and the minimum in the second forces a paired prefix. Allowable crossings give two equations with the same Catalan series.

## Prior work and scope

[Luo (2024), Table 3](https://math.dartmouth.edu/theses/undergrad/2024/Luo-thesis.pdf) proposed the enumeration. These entries were omitted from [Elizalde and Luo (2025), Table 4](https://arxiv.org/abs/2412.00336). We credit their opening-order observations and make no claim to have first detected numerical discrepancies.

## Reproduction

Run these commands in this folder with [Lean 4.19.0](lean-toolchain) and Python 3.10 or newer. Only the standard libraries are required. No Mathlib dependency is used. Leave Python assertions enabled.

~~~
lean -DwarningAsError=true ExtremeLetters.lean
python3 -B verify.py
~~~

**Lean.** The occurrence test is proved for arbitrary pairs of positions. Compares both enumerations with the formal coefficient recurrences through seven letters. The structural decomposition for arbitrary lengths is the written proof. The finite computations using native_decide rely on the Lean compiler through Lean.ofReduceBool. Compare the [axiom reports](lean-output.txt).

**Python.** Checks uniqueness and completeness of both decompositions against insertion through seven letters. The counts at six are 946 and 300. Compare the [recorded output](checks.txt).

## Build

The self-contained source uses standard fonts by default. Run the following command with Tectonic.

~~~
tectonic ExtremeLetters.tex
~~~

The posted PDF was built with Tectonic 0.17.0 and Times New Roman. For that typography on macOS, run these commands in a clean copy with the font installed.

~~~
printf '%s\n' '\def\UseLocalFonts{1}\input{ExtremeLetters.tex}' > local.tex
tectonic local.tex
~~~

The second command produces local.pdf. The release build used a populated cache with the --only-cached option.

Anand Kulkarni directed the investigation. OpenAI ChatGPT in Codex developed the argument, wrote the code and prepared the note. This preprint has not been peer reviewed.
