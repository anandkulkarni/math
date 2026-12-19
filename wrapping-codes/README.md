# Two cuts for a double-folded ring

[One-page proof](wrapping.pdf) · [LaTeX](wrapping.tex) · [Sampler and checks](wrapping.py) · [Lean lemma](Cuts.lean)

A shuffled list of positive tree degrees always has exactly two valid starting positions. Flip a fair coin between them and read cyclically. This gives an exact uniform wrapping code in linear time at fixed degree multiplicities, with no rejected shuffles.

For $N$ vertices with $N_f$ vertices of degree $f$ and degree sum $2N-2$, the number of codes is

$$
\Omega = \frac{2(N-1)!}{\prod_f N_f!}.
$$

This is an exposition of the cycle lemma applied to [van der Hoek, Rosa, Ghobadpour and Everaers, Eq. (18)](https://arxiv.org/abs/2512.18070). The same count appears for corner-rooted plane trees in [Bousquet-Mélou and Krattenthaler, Eq. (8)](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v33i4p52/pdf), with $N-1$ edges. No priority claim is intended.

## Why it works

Read degrees in discovery order. The root opens as many child slots as its degree. Each later vertex uses one slot and opens its degree minus one. Subtract two from each degree and track prefix sums, including the initial zero and excluding the final sum. The first occurrences of the minimum and the level just above it are exactly the two valid cuts. Every valid word has $N$ inverse rotations with marked cuts, including when the word is periodic.

This removes the premature closures discussed in the [follow-up paper](https://arxiv.org/abs/2605.18355). It samples the tightly folded code with a distinguished starting monomer. Spatial embeddings, stored length and interaction weights require separate treatment.

## Reproduce

Run from this directory. The PDF was built with Tectonic 0.17 and Times New Roman Bold installed.

```sh
tectonic wrapping.tex
python3 wrapping.py
lean Cuts.lean
```

- Python 3.13.6, standard library. Expected output is `1830270 290511 195`. For every positive degree word with the required sum from size 2 through 13, the script compares every cut against a direct slot simulation and checks the formula for each profile. The totals count input words, valid words and degree profiles respectively. To sample, run `python3 -c 'from wrapping import sample; print(sample([4,2,1,1,1,1]))'`.
- Lean 4.19.0, Std only, no mathlib. For any integer path starting at zero, ending at minus two after at least two steps and falling by at most one per step, `twoCuts` proves exactly two indices satisfy the rotated proper-prefix inequalities. The axiom audit returned `[propext, Quot.sound]`. The model correspondence, double count and sampler uniformity are proved informally in the PDF.

December 18, 2026. Anand Kulkarni directed the project. OpenAI ChatGPT in Codex developed the exposition, formalization and code. This note has not been peer reviewed.
