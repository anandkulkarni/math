# Minimum maximal packings of L polyominoes

31 December 2026 · [Paper](LClumsyPacking.pdf) · [LaTeX](LClumsyPacking.tex) · [Lean (partial)](LClumsyPacking.lean) · [Python](verify.py) · [Expected output](checks.txt)

Write $1\le a\le b$ for the two arm lengths excluding the shared corner. On a square of side $a+b+1$, let $e=[a=1]$. Two copies suffice exactly when $b\le a+1+e$, three are needed in the remaining range through $2a+2+e$, and four are needed beyond it. Only rotations and translations are allowed.

## Proof outline

Pairs of segments give closed rectangles of forbidden displacements. Critical anchor positions suffice to check each construction. Necessary difference constraints exclude all smaller maximal packings.

## Prior work and scope

Question 4.3 of [Miller, O’Connor and Shank (2022)](https://arxiv.org/abs/2203.06675) asks for all thresholds, including whether five are necessary. Their equal-arm case and two individual conjectures are discussed in the [published paper](https://journals.calstate.edu/pump/article/download/3638/3429). Transposing the whole board exchanges the arms while preserving rotation-only placements.

## Reproduction

Run these commands in this folder with [Lean 4.19.0](lean-toolchain) and Python 3.10 or newer. Only the standard libraries are required. No Mathlib dependency is used. Leave Python assertions enabled.

~~~
lean -DwarningAsError=true LClumsyPacking.lean
python3 -B verify.py
~~~

**Lean.** The Lean lemmas upperCoverage and lowerCoverage show that the affine families cover each prescribed construction size and each smaller positive packing size. The geometric translation and symbolic contradiction search rely on the paper and Python. The finite Lean checks use a separate bit-mask search. The two finite calculations give 3 for (3,6) and 4 for (2,7). The finite computations using native_decide rely on the Lean compiler through Lean.ofReduceBool. Compare the [axiom reports](lean-output.txt).

**Python.** Verifies both symbolic bounds on unbounded affine families. An independent cell-set solver compares against the formula on 40 finite L boards. Compare the [recorded output](checks.txt).

## Build

The self-contained source uses standard fonts by default. Run the following command with Tectonic.

~~~
tectonic LClumsyPacking.tex
~~~

The posted PDF was built with Tectonic 0.17.0 and Times New Roman. For that typography on macOS, run these commands in a clean copy with the font installed.

~~~
printf '%s\n' '\def\UseLocalFonts{1}\input{LClumsyPacking.tex}' > local.tex
tectonic local.tex
~~~

The second command produces local.pdf. The release build used a populated cache with the --only-cached option.

Anand Kulkarni directed the investigation. OpenAI ChatGPT in Codex developed the argument, wrote the code and prepared the note. This preprint has not been peer reviewed.
