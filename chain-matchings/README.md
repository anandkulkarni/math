# Extremal maximal matchings in hexagonal chains

31 December 2026 · [Paper](Chain-Matchings.pdf) · [LaTeX](Chain-Matchings.tex) · [Lean proof](Chains.lean) · [Python verifier](verify.py) · [Exact counts](checks.txt)

A matching is maximal when no edge can be added. We count all maximal matchings, of every size. Consecutive hexagons in a phenylene chain are joined by a square. In a benzenoid chain they share an edge. With **A** for straight, **B** for left and **C** for right, a chain of *h* hexagons is described by *h* − 2 letters, one for each interior hexagon.

## Results

**The straight phenylene chain first loses at 16 hexagons.** Turn left at hexagons 4, 7, 10 and 13, giving the word `AABAABAABAABAA`. This word and its reflection are the only maximizers at 16.

| Phenylene chain | Maximal matchings |
| --- | ---: |
| Four turns | 434,700,017,131,123 |
| Straight | 434,690,779,328,099 |
| Difference | 9,237,803,024 |

The straight chain wins uniquely from 4 through 15. Appending any number of straight steps to the example beats the straight chain of the same length, disproving the maximum claim of Chen and Zhang’s Conjecture 5.1 for every *h* ≥ 16. The paper leaves the exact maximizers for *h* > 16 open.

**Helicenes minimize the count in both families.** Turning left at every step or right at every step gives all the minima, except that the two alternating words also minimize at four hexagons in the benzenoid family. This proves the Došlić–Short inequality and the minimum claims of Chen and Zhang’s Conjectures 5.1 and 5.2.

## Proof idea

A maximal matching leaves no two adjacent vertices unmatched. At a cut between rings, eight states record which boundary vertices are unmatched, matched on the ring, or matched elsewhere. We compare two possible beginnings of a chain against every continuation. Sometimes changing a turn increases the count unless the rest of the chain is also reflected. A finite set of strict inequalities proves that a minimizing chain can always extend its initial run of identical turns, with the four-ring exception above. For the counterexample, three straight extensions make all eight differences positive, so any common continuation preserves the advantage.

## Prior work

* [Došlić and Short, 2015](https://arxiv.org/abs/1511.00590), Conjecture 5.1, published as [Conjecture 5.19 in 2021](https://doi.org/10.2298/AADM161106003D). Their preprint already records the four-ring tie at 288 in Corollary 4.5.
* [Shi and Deng, 2023](https://doi.org/10.1016/j.amc.2023.127922), Theorem 2.6, gave a matrix product for the benzenoid count.
* [Chen and Zhang, 2025](https://doi.org/10.2298/FIL2533981C), Theorems 3.2 and 4.2, give counting formulas for both families. See [Conjectures 5.1 and 5.2 on p. 11996](https://www.pmf.ni.ac.rs/filomat-content/2025/39-33/39-33-24-28109.pdf#page=16).
* [Deng, Zhao and Li, 2026](https://doi.org/10.46793/match.96-3.33925) optimize the number of maximal matchings of minimum size. The results here concern the sum over all sizes.

We found no earlier resolution of these extremal questions in the sources checked. This search cannot establish priority.

## Reproduce

Run from this directory with [Lean 4.19.0](lean-toolchain) and Python 3.10 or newer. Both checks use only the standard libraries. The Python run used 3.15.3.

```sh
lean -DwarningAsError=true Chains.lean
python3 -B verify.py
```

**Lean.** [Expected axiom reports](lean-output.txt) contain only subsets of `propext`, `Classical.choice` and `Quot.sound`. The finite certificates use kernel reduction. No Mathlib dependency is required.

| Declaration | What it proves for the eight-state recurrences |
| --- | --- |
| `Chains.heliceneMin` | Both minimum inequalities for every word |
| `Chains.witness` | The two counts and strict inequality at 16 |
| `Chains.counterFamily` | The strict inequality after every number of straight extensions |
| `Chains.arbitrarySuffix` | The strict inequality for any common suffix after three straight extensions |

**Python.** The [expected output](checks.txt) ends with `All checks passed.` The program derives the matrices by local enumeration, checks the Lean coefficients, reproduces the comparison table and checks all 7,174,449 words for the phenylene maximum from 4 through 16 hexagons. It also verifies agreement for every word with transcriptions of the published formulas by closing the joint row span over the rationals. The dimensions are 8 and 9. A separate edge-by-edge count checks selected graphs.

**Scope.** Lean starts from the recurrences. The paper proves their correspondence with graph matchings and classifies equality. The finite search for the first failure of the maximum claim runs in Python. Those steps are outside the Lean formalization.

## Build the paper

Run `tectonic Chain-Matchings.tex` with [chain.pdf](chain.pdf) beside it. The source defaults to standard fonts and includes a text fallback for the diagram. The optional [draw.py](draw.py) regenerates the diagram with ReportLab. To match the posted typography, use Tectonic 0.17.0 with Times New Roman and Menlo installed and run the following in a fresh copy of the folder.

```sh
printf '%s\n' '\def\UseLocalFonts{1}\input{Chain-Matchings.tex}' > local.tex
tectonic local.tex
```

The resulting `local.pdf` is the paper. The release build used the populated Tectonic cache with `tectonic -C local.tex`.

Anand Kulkarni directed the investigation. OpenAI ChatGPT in Codex developed the proofs and code and prepared the note. This preprint has not been peer reviewed.
