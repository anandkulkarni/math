# A boundary correction for domination in benzenoids

31 December 2026 · [Paper](BenzenoidBoundary.pdf) · [LaTeX](BenzenoidBoundary.tex) · [Lean (partial)](BenzenoidBoundary.lean) · [Python](verify.py) · [Expected output](checks.txt)

For a simple filled hexagonal lattice cycle, let $b$ count degree-two vertices and $t$ be the matching number on those vertices. The sharp bound $4\gamma\le n+b-t$ implies $\gamma\le m/2-h$ for $m$ edges and $h$ cells. A four-cell zigzag attains the first bound.

## Proof outline

Colour the infinite lattice with four colours. Two adjacent degree-two vertices lack the same colour in their closed neighbourhoods. A single addition repairs both. A matching gives the saving.

## Prior work and scope

[Hutchinson et al. (2018), Section 4](https://math1um.github.io/Research/r24.pdf) ask about general benzenoids. The [2021 publisher abstract](https://doi.org/10.1007/s10910-021-01243-5) specifies catacondensed systems. The full 2021 text was unavailable for comparison, so priority for the corollary remains uncertain. [Earlier lattice work](https://arxiv.org/abs/2303.03143) addresses efficient domination on the infinite grid.

## Reproduction

Run these commands in this folder with [Lean 4.19.0](lean-toolchain) and Python 3.10 or newer. Only the standard libraries are required. No Mathlib dependency is used. Leave Python assertions enabled.

~~~
lean -DwarningAsError=true BenzenoidBoundary.lean
python3 -B verify.py
~~~

**Lean.** The colour lemmas check the local identities. The theorems corrected and boundary derive both inequalities from the cost and counting hypotheses. The paper supplies the lattice construction, matching and turn arguments. Compare the [axiom reports](lean-output.txt).

**Python.** Constructs dominating sets on 1,058 patches of up to six cells modulo translation. Checks six disjoint closed neighbourhoods in the four-cell example. Compare the [recorded output](checks.txt).

## Build

The self-contained source uses standard fonts by default. Run the following command with Tectonic.

~~~
tectonic BenzenoidBoundary.tex
~~~

The posted PDF was built with Tectonic 0.17.0 and Times New Roman. For that typography on macOS, run these commands in a clean copy with the font installed.

~~~
printf '%s\n' '\def\UseLocalFonts{1}\input{BenzenoidBoundary.tex}' > local.tex
tectonic local.tex
~~~

The second command produces local.pdf. The release build used a populated cache with the --only-cached option.

Anand Kulkarni directed the investigation. OpenAI ChatGPT in Codex developed the argument, wrote the code and prepared the note. This preprint has not been peer reviewed.
