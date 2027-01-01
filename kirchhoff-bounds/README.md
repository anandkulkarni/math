# Comparing two degree–Kirchhoff lower bounds

31 December 2026 · [Paper](KirchhoffBounds.pdf) · [LaTeX](KirchhoffBounds.tex) · [Lean (partial)](KirchhoffBounds.lean) · [Python](verify.py) · [Expected output](checks.txt)

For a simple connected graph on $n\ge3$ vertices, bound (6) of Palacios dominates bound (3) with equality precisely for complete graphs. Among connected noncomplete graphs the maximum of $(B_3-B_1)/(B_6-B_1)$ tends to $15/56$.

## Proof outline

An exact square isolates the gain from majorization. Localizing an inverse-degree edge sum controls the gain on low-degree vertices. A clique with a growing but sublinear number of pendant trees attains the limiting ratio.

## Prior work and scope

[Palacios (2016), p. 254](https://match.pmf.kg.ac.rs/electronic_versions/Match76/n1/match76n1_251-254.pdf) posed the comparison. [Cavers, Fallat and Kirkland (2010), Theorem 6](https://www.sciencedirect.com/science/article/pii/S0024379510000686) provide the inverse-degree estimate.

## Reproduction

Run these commands in this folder with [Lean 4.19.0](lean-toolchain) and Python 3.10 or newer. Only the standard libraries are required. No Mathlib dependency is used. Leave Python assertions enabled.

~~~
lean -DwarningAsError=true KirchhoffBounds.lean
python3 -B verify.py
~~~

**Lean.** The lemmas baseline, gain and denom prove the cleared polynomial identities over integers. The real inequalities, graph estimates and limit argument are written proofs. Compare the [axiom reports](lean-output.txt).

**Python.** Uses exact comparisons with quadratic radicals on 28,262 labelled graphs with no isolated vertices of orders three to six. The four counts are 4, 41, 768 and 27,449. Compare the [recorded output](checks.txt).

## Build

The self-contained source uses standard fonts by default. Run the following command with Tectonic.

~~~
tectonic KirchhoffBounds.tex
~~~

The posted PDF was built with Tectonic 0.17.0 and Times New Roman. For that typography on macOS, run these commands in a clean copy with the font installed.

~~~
printf '%s\n' '\def\UseLocalFonts{1}\input{KirchhoffBounds.tex}' > local.tex
tectonic local.tex
~~~

The second command produces local.pdf. The release build used a populated cache with the --only-cached option.

Anand Kulkarni directed the investigation. OpenAI ChatGPT in Codex developed the argument, wrote the code and prepared the note. This preprint has not been peer reviewed.
