# Minimum maximal packings of symmetric T polyominoes

31 December 2026 · [Paper](TClumsyPacking.pdf) · [LaTeX](TClumsyPacking.tex) · [Lean (partial)](TClumsyPacking.lean) · [Python](verify.py) · [Expected output](checks.txt)

Take a crossbar of length $2a+1$ and a stem of $b$ additional cells. The square board has side $2a+b+1$. Two copies suffice when $3b\ge2a-1$ and $b\le2a+1$, or when $3a+1\le b\le4a+1$. Of the remaining cases, those with $2b\ge a-1$ and $b\le6a+2$ need three copies. All others need four.

## Proof outline

Explicit maximal packings cover the parameter ranges. For each smaller size, orientation classes and necessary inequalities in the anchor displacements yield finite contradiction trees. Only rotations and translations are allowed.

## Prior work and scope

Question 4.4 of [Miller, O’Connor and Shank (2022)](https://arxiv.org/abs/2203.06675) concerns symmetric tees. The four-copy construction is from the [published paper](https://journals.calstate.edu/pump/article/download/3638/3429). The asymmetric case is a different question.

## Reproduction

Run these commands in this folder with [Lean 4.19.0](lean-toolchain) and Python 3.10 or newer. Only the standard libraries are required. No Mathlib dependency is used. Leave Python assertions enabled.

~~~
lean -DwarningAsError=true TClumsyPacking.lean
python3 -B verify.py
~~~

**Lean.** The Lean lemmas upperCoverage and lowerCoverage show that the affine families cover each prescribed construction size and each smaller positive packing size. The geometric translation and symbolic contradiction search rely on the paper and Python. The finite Lean checks use a separate bit-mask search. At a = 2 the counts for b = 5, 6 and 7 are 2, 3 and 2. The two four-copy examples are (4,1) and (1,9). The finite computations using native_decide rely on the Lean compiler through Lean.ofReduceBool. Compare the [axiom reports](lean-output.txt).

**Python.** Checks the symbolic families using exact inequalities and solves 40 finite T boards directly using cell sets. Compare the [recorded output](checks.txt).

## Build

The self-contained source uses standard fonts by default. Run the following command with Tectonic.

~~~
tectonic TClumsyPacking.tex
~~~

The posted PDF was built with Tectonic 0.17.0 and Times New Roman. For that typography on macOS, run these commands in a clean copy with the font installed.

~~~
printf '%s\n' '\def\UseLocalFonts{1}\input{TClumsyPacking.tex}' > local.tex
tectonic local.tex
~~~

The second command produces local.pdf. The release build used a populated cache with the --only-cached option.

Anand Kulkarni directed the investigation. OpenAI ChatGPT in Codex developed the argument, wrote the code and prepared the note. This preprint has not been peer reviewed.
