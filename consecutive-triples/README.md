# From nonnesting words to consecutive triples

31 December 2026 · [Paper](ConsecutiveTriples.pdf) · [LaTeX](ConsecutiveTriples.tex) · [Lean (partial)](ConsecutiveTriples.lean) · [Python](verify.py) · [Expected output](checks.txt)

Let $S$ consist of patterns $xyzx$ on three distinct ranks and contain 1231 and 3213. If $b_m$ counts permutations avoiding the corresponding consecutive triples $yxz$, the exponential generating function of the double words is $1/(1-\sum_{m\ge1}b_m z^m/m!)$.

## Proof outline

Three open letters would force a forbidden pattern. At height at most two each component has a fixed closing schedule. Distributing labels over the ordered list of components gives the series.

## Prior work and scope

[Luo (2024), Table 3](https://math.dartmouth.edu/theses/undergrad/2024/Luo-thesis.pdf) proposed the enumeration. These entries were omitted from [Elizalde and Luo (2025), Table 4](https://arxiv.org/abs/2412.00336). We credit their opening-order observations and make no claim to have first detected numerical discrepancies. [Kitaev and Mansour (2002), Proposition 3](https://arxiv.org/pdf/math/0209340) already counted the ordinary components for the base pair, up to reversal. The all-six case is Elizalde and Luo’s Theorem 3.32.

## Reproduction

Run these commands in this folder with [Lean 4.19.0](lean-toolchain) and Python 3.10 or newer. Only the standard libraries are required. No Mathlib dependency is used. Leave Python assertions enabled.

~~~
lean -DwarningAsError=true ConsecutiveTriples.lean
python3 -B verify.py
~~~

**Lean.** The occurrence test is proved for arbitrary pairs of positions. Proves the cyclic-order lemma for three open letters of arbitrary distinct ranks and compares the counts with the series for all 16 sets through six letters. The all-order component decomposition is in the paper. The finite computations using native_decide rely on the Lean compiler through Lean.ofReduceBool. Compare the [axiom reports](lean-output.txt).

**Python.** Checks the inverse construction and all 16 counts through six letters, plus the two component specializations. The two examples at six have counts 16,448 and 14,015. Compare the [recorded output](checks.txt).

## Build

The self-contained source uses standard fonts by default. Run the following command with Tectonic.

~~~
tectonic ConsecutiveTriples.tex
~~~

The posted PDF was built with Tectonic 0.17.0 and Times New Roman. For that typography on macOS, run these commands in a clean copy with the font installed.

~~~
printf '%s\n' '\def\UseLocalFonts{1}\input{ConsecutiveTriples.tex}' > local.tex
tectonic local.tex
~~~

The second command produces local.pdf. The release build used a populated cache with the --only-cached option.

Anand Kulkarni directed the investigation. OpenAI ChatGPT in Codex developed the argument, wrote the code and prepared the note. This preprint has not been peer reviewed.
