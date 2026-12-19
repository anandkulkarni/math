# A single interior point gives unbounded shortcuts in polygon flip distance

[Read the proof (PDF)](Pointihedron.pdf) · [LaTeX source](Pointihedron.tex) · [Explicit 348-vertex example](example-348.json)

Two triangulations of a strictly convex 348-gon have ordinary flip distance **382**. Allowing insertion and deletion of one fixed interior point reduces the distance to **381**, including both operations. Consequently every shortest path uses the point. This gives a counterexample to [Parlier and Pournin, Conjecture 5.6 in the arXiv version](https://arxiv.org/abs/1602.04576).

## How large can the saving be?

For integers $m\ge12$ and $L\ge3m-9$, set $n=m(L+2)$ and $M=m(L+1)$. In every strictly convex $n$-gon the construction gives endpoints and an open set of point placements satisfying the appendix condition with distances

$$d(U,V)=M+5m-14,\qquad D_p(U,V)=M+4m-3.$$

A single insertion and deletion suffice to save $m-11$ moves. Taking $L=3m-9$ and padding the polygon gives a strict shortcut for every $N\ge348$ and savings of order at least $\sqrt N$ as $N$ grows. The smallest example in this family uses $m=12$, $L=27$. Minimality among all counterexamples is open here.

## Proof idea

Long boundary chains force any sufficiently short ordinary walk to visit prescribed ears in order after contraction to an $m$-gon. A potential argument gives an exact cost of $5(m-3)$ for this smaller problem. With the interior point present, a star can release each ear and absorb it again. The appendix proves optimality even when repeated insertions are allowed, by replacing the star with a marked face.

## Reproduce the checks

Run these commands in this directory. The JavaScript needs Node.js 18 or later and no packages. The Lean proof uses Lean 4.19.0 without Mathlib.

```sh
node verify.js
node audit.js
lean OrderedEars.lean
tectonic Pointihedron.tex
```

* [verify.js](verify.js) replays both walks using exact integer predicates for six examples. The lower bounds come from the paper. In the JSON file, coordinates are decimal strings, `moves` uses the point and `ordinaryMoves` stays ordinary. A flip records the old diagonal followed by the new one.
* [audit.js](audit.js) enumerates 310,726 dissection states for the reduced 12-gon and finds ordered-ear cost 44 by breadth-first search. This checks one instance of the marked-face lemma.
* [OrderedEars.lean](OrderedEars.lean) proves the ordinary ordered-ear lower bound under abstract local move hypotheses. The geometric reduction, the verification of those hypotheses for polygon flips and the marked-face argument are written proofs. The complete theorem has not been formalized.

## Attribution

Research session initiated by Anand Kulkarni, 18 December 2026. OpenAI ChatGPT proposed the construction and proof, drafted the manuscript and generated the verification code. This is a research note awaiting independent review.
