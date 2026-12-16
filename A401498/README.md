# Simple crossings on the Archimedean spiral

[Proof (PDF)](A401498.pdf) · [LaTeX source](A401498.tex) · [Lean proof](A401498.lean) · [Python verifier](verify_A401498.py) · [First 100 terms](b401498.txt)

Scott R. Shannon wrote “It is likely all vertices are simple” in the comments to [OEIS A401498](https://oeis.org/A401498). He added the sentence in [revision 10, October 28, 2026](https://oeis.org/history/view?seq=A401498&v=10).

For $k=0,1,2,\ldots$, draw the circle centered at $p_k=k(\cos k,\sin k)$ through $p_{k+1}$. **Every intersection is a transverse crossing of exactly two circles.** The result holds for every nonzero real algebraic angular step.

## Proof idea

Vary the step $\theta$. A tangency or triple intersection forces a Gram determinant to vanish. This determinant is a rational polynomial in $\cos\theta$. By the Hermite–Lindemann theorem, a zero at a nonzero algebraic step would force the polynomial to vanish identically.

At step zero, the determinant for three distinct indices $a,b,c$ is

$$
-\frac{1}{4}(a-b)^2(b-c)^2(c-a)^2.
$$

For two circles, the only index gap that survives the same test is 2. At step $\pi$ the center distance is then 2 and the radii differ by 4, ruling out tangency. See the [one-page proof](A401498.pdf) for the details and the resulting relation between vertex and face counts.

## Lean verification

[`A401498.lean`](A401498.lean) proves the simple-crossing theorem for the entire infinite family. In the namespace `SpiralCircles`, `OnCircle` uses the squared distance from each center to the next. The predicate `Simple` requires a nonzero determinant of the two radius vectors at every common point and excludes any point on three distinct circles.

- `simple_crossings` proves this for every nonzero real algebraic step, including the transcendence argument. The formal proof doubles the Gram entries to avoid denominators.
- `A401498` specializes the theorem to one radian.

To reproduce the check, open the [Lean playground](https://live.lean-lang.org/), select **Stable Release (v4.37.0 with mathlib, cslib)** and paste the entire file. Alternatively, in a Lean 4.37.0 project with mathlib v4.37.0, copy the file to the project root and run `lake env lean A401498.lean`.

The stable playground accepted both theorems. Both `#print axioms` commands reported only `propext`, `Classical.choice` and `Quot.sound`. The Euler formula argument about face counts, the table of terms and the companion A401600 certificates are outside this formalization.

## Computational verification

Run `python3 verify_A401498.py` in this directory with Python 3.9 or later. The script uses only the standard library. It checks the two determinant identities by exact polynomial interpolation, then recomputes the first 100 terms using interval arithmetic and compares them with the included b-file. The general proof is independent of the calculation.

A successful run prints

~~~text
Verified both polynomial identities and 100 terms of A401498.
~~~

To rebuild the paper, run `tectonic A401498.tex` or `pdflatex A401498.tex`.

## Related result

The [companion note on A401600](../A401600/) certifies a twelve-sided face and examples with more than two digons.

*Contributed by Anand Kulkarni, December 16, 2026. OpenAI Codex developed the proof, formalized it in Lean and wrote the note and Python verifier. The note has not been peer reviewed.*
