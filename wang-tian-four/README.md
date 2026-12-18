# The missing arc in the Wang–Tian problem

Anand Kulkarni · December 18, 2026 · Research note, not peer reviewed

[Paper](note.pdf) · [LaTeX](note.tex) · [Lean lemmas](Counts.lean) · [Enumeration](check.py)

For every $n \ge 8$, the maximum number of arcs in a simple digraph allowing opposite arcs and containing no 4-strongly connected subdigraph is

$$
\binom{n}{2}+4(n-3)-\epsilon_n,
$$

where $\epsilon_n$ is zero for multiples of three and one otherwise. Thus [Wang and Tian’s Conjecture 1](https://arxiv.org/abs/2605.01269) overcounts by one in two residue classes for $k=4$. This gives the lower endpoint of [Gadagkar’s bounds](https://aixiv.online/abs/2612.03497). No priority claim is made.

## Proof idea

Count reciprocated pairs as undirected edges. Equality in the separator bound requires an independent triple shared by two extremal sides. The exceptional seven-vertex graph has no such triple. Induction then forces both side orders, and hence the total order, to be divisible by three. The ordered block construction attains the bound.

## Reproduction and scope

- Run `tectonic note.tex` to build the two-page paper.
- Run `lean Counts.lean` with Lean 4.19.0 and Std only. Both `split` and `seven` report only propext, Classical.choice and Quot.sound. These check the counting implications given the side bounds. The graph definitions, separation, induction over graphs and construction remain informal.
- Run `python3 check.py` with the Python 3 standard library. Expected output is `315 0`. Of 20,349 labeled seven-vertex graphs with 16 edges, 315 avoid a 4-connected subgraph and zero of those have an independent triple. The proof does not depend on this enumeration.

Anand Kulkarni initiated the project. OpenAI ChatGPT developed the argument and prepared the note and checks.
