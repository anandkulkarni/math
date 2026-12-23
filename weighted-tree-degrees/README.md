# Sampling weighted tree degrees without a quadratic table

[Paper](degrees.pdf) · [LaTeX source](degrees.tex) · [Python sampler and tests](tree_sampler.py) · [Lean cancellation lemma](Split.lean)

This companion to [Two cuts for a double-folded ring](../wrapping-codes) deals with the preceding step. How do we draw the vertex degrees when the functionalities have prescribed weights?

## Method

In Appendix A.7 of P. H. W. van der Hoek’s thesis, each vertex of degree $k+1$ contributes $w_k=\exp(\beta\mu_{k+1})/k!$, with zero weight for forbidden degrees. The sum of the indices must be $N-2$. Split the labels in half and sample how much of that total goes to the left. The mass for a split is the product of the two child coefficients of the corresponding powers of the weight polynomial. Recursing cancels all internal masses and leaves the desired product law divided by its normalizer.

There are at most two block sizes per level. Sharing coefficient rows gives $O(N\log^2 N)$ setup with FFT multiplication and $O(N\log N)$ operations per labelled sample for arbitrary support. The implementation uses exact integer Karatsuba multiplication for rational weights, giving $O(N^{\log_2 3}\log N)$ setup. These are arithmetic counts. Large integers can be expensive. For fixed bounded support the original table has cheaper repeated draws once built.

The paper also describes a count-only adaptation of [Devroye’s multinomial method](https://luc.devroye.org/gw-simulation.pdf) for fixed weights. See also [probabilistic convolution trees](https://www.jmlr.org/papers/volume22/17-474/17-474.pdf). No priority claim is intended.

## Reproduce

Run `tectonic degrees.tex` to build the paper. Run `python3 tree_sampler.py` with Python 3.9 or later, standard library only. For activities 1, 2, 3, 4 at degrees 1 through 4, multiply the factorial-adjusted weights by 6 to get integers.

    from tree_sampler import Sampler
    from collections import Counter
    model = Sampler(100, [6, 12, 9, 4])
    counts = Counter(model.sample())

The tests compare the full recursive law against enumeration for four profiles through size eight, check polynomial products against ordinary multiplication, and check Cayley normalization at 35, 64 and 101 vertices. Expected output follows.

    Exact labelled probabilities verified: 2321
    Cayley normalization and Karatsuba checks passed

Run `lean Split.lean` with Lean 4.19.0 (Std only, no mathlib). Outcome.cancellation proves the cross-multiplied telescoping identity for every binary outcome tree with natural number masses. The axiom audit returned propext and Quot.sound. A full verification would also need formal models of the random sampler and arithmetic costs. The coefficient law, complexity analysis and local limit argument remain informal.

December 23, 2026. Anand Kulkarni directed this investigation. OpenAI ChatGPT in Codex developed the argument, exposition and code. The note has not been peer reviewed.
