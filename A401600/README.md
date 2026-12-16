# Faces of spiral circles

[Proof (PDF)](A401600.pdf) · [LaTeX source](A401600.tex) · [Figure](face349.pdf) · [Python verifier](verify_A401600.py) · [Boundary certificates](faces.csv)

Scott R. Shannon asked in the comments to [OEIS A401600](https://oeis.org/A401600) whether more than two digons could occur for $n>2$. He also suggested that ten sides might be the maximum for a bounded face. Both remarks appear in [revision 9, October 31, 2026](https://oeis.org/history/view?seq=A401600&v=9).

Draw the circles centered at $p_k=k(\cos k,\sin k)$ through $p_{k+1}$ for $0\le k<n$, with angles in radians. A digon is a bounded face with two circular arcs. The following examples show that both observed counts can be exceeded.

| Circles | Certified bounded faces |
| ---: | --- |
| 224 | At least three digons |
| 315 | An 11-sided face |
| 349 | A 12-sided face |
| 1176 | At least four digons |

These are lower bounds. The examples leave the global maxima and the earliest occurrences undetermined.

## How the certificates work

Each row of [faces.csv](faces.csv) encodes a cyclic list of signed, zero-based circle indices. A positive sign specifies counterclockwise travel and a negative sign specifies clockwise travel. At each change of circle, select the crossing that turns left. The [companion theorem](../A401498/) excludes tangencies and triple crossings.

For each proposed arc, a determinant test places every other crossing on the opposite side of its chord. This proves that the arc is one edge. A positive arc puts the face inside a disk, and the arrangement is connected. The cycles for each fixed $n$ use disjoint sets of circles, so the faces are distinct.

## Verification

Run `python3 verify_A401600.py` from this directory with Python 3.9 or later. The script uses only the standard library. It embeds the same nine cycles as the CSV. It uses outward-rounded integer intervals to certify all necessary intersection signs and 28,692 strict chord inequalities. It verifies the listed faces without enumerating all faces.

Expected output

~~~text
n=224: certified face sizes [2, 2, 2] (2104 strict chord tests)
n=315: certified face sizes [11] (5448 strict chord tests)
n=349: certified face sizes [12] (6590 strict chord tests)
n=1176: certified face sizes [2, 2, 2, 2] (14550 strict chord tests)
~~~

To rebuild the paper, put `face349.pdf` beside the source and run `tectonic A401600.tex`.

*Contributed by Anand Kulkarni, December 16, 2026. OpenAI Codex found the examples, wrote the note and verifier, and checked the boundaries independently. This computer-assisted proof has not been formalized in a proof assistant or peer reviewed.*
