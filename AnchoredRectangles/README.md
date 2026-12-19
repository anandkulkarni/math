# Lower-left anchored rectangles

Anand Kulkarni · December 18, 2026 · Research notes developed with OpenAI ChatGPT and Codex

Given finitely many points in the unit square including the origin, can interior-disjoint, axis-parallel rectangles with those lower-left corners cover half the square? No rectangle may contain an input point in its interior. **The general half-area conjecture remains open here.**

## A proposed universal guarantee of 40.2616%

Read [the geometric proof](Crowns.md) followed by [the improved estimate](Grouped.md). Starting from the 39% analysis of [Damerius, Kaaser, Kling and Schneider](https://arxiv.org/abs/2102.08181), we charge less for two triangles near the boundary, then bound that discount jointly across consecutive towers. The paper also gives examples below 43.3% for this algorithm.

## Half coverage

- [Recursive families](Recursive.md) include every union of two increasing chains. [A sharper bound](WidthTwoSharp.md) treats that special case.
- [Through 31 points](ThirtyOne.md) gives a computer-assisted argument including the origin in the count. [Through 15 points](SharpFifteen.md) gives the sharp bound.
- [A limitation of strip partitions](Strips.md) gives 55 points on which both natural partitions fall short, although another packing covers more than 59.76%.

## Verification

Run `node constants.js` for 31 rational inequalities and `sh verify.sh` with a C++17 compiler for the finite calculations. The latter compares each program's output to its companion text file. The geometric arguments and reductions require separate review. These AI-assisted drafts have not been formally verified in Lean or peer reviewed. No priority claim is made.
