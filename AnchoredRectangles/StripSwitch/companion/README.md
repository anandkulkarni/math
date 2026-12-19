# Anchored rectangles with the original tiling

December 19, 2026. Anand Kulkarni directed the project. OpenAI ChatGPT and Codex developed the arguments, text and code.

These papers analyze the tiling of [Damerius, Kaaser, Kling and Schneider](https://doi.org/10.4230/LIPIcs.ICALP.2021.61) for finite sets in the unit square containing the origin. The [main paper](../StripSwitch.pdf) changes the packing when the local estimate fails.

## Two arms

[Paper](TwoArms.pdf) · [LaTeX](TwoArms.tex) · [Arithmetic checker](armscheck.py) · [Output](checks.txt)

The proposed 41.3680% guarantee retains the original staircase tiles. The proof bounds the charge of each tile by tracking its two arms near the axes and summing over disjoint towers. The checker tests 93 scalar inequalities and the polynomial reductions. Sections 12 and 14 make explicit the curvature estimate and the positive part needed when one term is negative.

## Limits of weighted tower estimates

[Paper](Limits.pdf) · [LaTeX](Limits.tex) · [Upper bounds](limits.py) · [Matching estimate](uniform.py)

Two families of test staircases constrain a proof using the specified tower weight and scalar coefficients. Optimizing the density at these fixed coefficients gives a guarantee between 41.368296% and 41.368297%. Section 1 specifies the assumptions for the wider class of estimates. These ceilings apply only to those inequalities. They leave open how much area the packing can cover.

## Reproduction

The release used Tectonic 0.17.0, Latin Modern and Python 3.13.6. Run these commands here.

~~~sh
tectonic TwoArms.tex
tectonic Limits.tex
python3 armscheck.py | diff -u checks.txt -
python3 limits.py | diff -u bounds.txt -
python3 uniform.py | diff -u uniform.txt -
~~~

Expect no differences from [the tiling calculation](checks.txt), [the upper bounds](bounds.txt) and [the density calculation](uniform.txt). The optional [staircase experiment](stress.py) uses floating point. Run `python3 stress.py 700000` to sample seven families and compare with [the diagnostic log](stress.txt). The experiment is separate from the proof.

The exact checks cover numerical reductions. The geometry, calculus and passage to limiting staircases remain informal. Neither paper has been verified in Lean or peer reviewed.
