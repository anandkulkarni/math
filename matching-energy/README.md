# The first matching energies of odd unicyclic graphs

31 December 2026 · [Paper](MatchingEnergy.pdf) · [LaTeX](MatchingEnergy.tex) · [Lean (partial)](MatchingEnergy.lean) · [Python](verify.py) · [Expected output](checks.txt)

For odd $n\ge7$ and odd girth, the top $1+\lfloor(n+1)/4\rfloor$ connected unicyclic graphs in decreasing matching energy are cycles of lengths $n,n-2,\ldots,2\lfloor n/4\rfloor+1$ with the remaining vertices in a single attached path.

## Proof outline

A common polynomial bounds the competitors. A four-variable recurrence reduces the fork case to 24 bases. Nine rigorous lower sums compare the envelope with the last graph on the list.

## Prior work and scope

[Chen, Liu and Shi (2016), Section 5](https://match.pmf.kg.ac.rs/electronic_versions/Match75/n2/match75n2_315-330.pdf) give fixed-girth and path comparisons. The printed rank can be fractional, so the paper specifies the girths explicitly. [Chen and Liu (2015)](https://doi.org/10.1016/j.amc.2015.06.115) treat bipartite unicyclic graphs.

## Reproduction

Run these commands in this folder with [Lean 4.19.0](lean-toolchain) and Python 3.10 or newer. Only the standard libraries are required. No Mathlib dependency is used. Leave Python assertions enabled.

~~~
lean -DwarningAsError=true MatchingEnergy.lean
python3 -B verify.py
python3 -B graphs.py
~~~

**Lean.** The lemma forkCases checks the 24 coefficient bases by kernel reduction. The lemma intervals verifies the nine integer sums by homogeneous evaluation. The graph reduction, path induction and integral bounds remain in the paper. The finite computations using native_decide rely on the Lean compiler through Lean.ofReduceBool. Compare the [axiom reports](lean-output.txt).

**Python.** One script checks binomial expansions and the nine sums with rational arithmetic. The smallest scaled sum is 3,592,243. The [independent graph enumeration](graphs.py) checks the polynomial envelope and path ordering on 9,711 isomorphism classes at orders 7, 9, 11 and 13. Compare the [recorded output](checks.txt).

## Build

The self-contained source uses standard fonts by default. Run the following command with Tectonic.

~~~
tectonic MatchingEnergy.tex
~~~

The posted PDF was built with Tectonic 0.17.0 and Times New Roman. For that typography on macOS, run these commands in a clean copy with the font installed.

~~~
printf '%s\n' '\def\UseLocalFonts{1}\input{MatchingEnergy.tex}' > local.tex
tectonic local.tex
~~~

The second command produces local.pdf. The release build used a populated cache with the --only-cached option.

Anand Kulkarni directed the investigation. OpenAI ChatGPT in Codex developed the argument, wrote the code and prepared the note. This preprint has not been peer reviewed.
