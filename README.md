# Math

Mathematical notes and computer-assisted proofs from Anand Kulkarni.

## Number theory

| Paper | PDF | LaTeX source | Verification | Data |
| --- | --- | --- | --- | --- |
| [The fifth term of OEIS A373348](https://github.com/anandkulkarni/math/tree/main/A373348) | [PDF](A373348/A373348.pdf) | [TeX](A373348/A373348.tex) | [Python](A373348/verify_A373348.py) | [b-file](A373348/b373348.txt) |

[OEIS A373348](https://oeis.org/A373348) asks which squarefree integers $k$ divide a number that has both $k$ decimal digits and exactly $k$ positive divisors. The first four terms are $1, 11, 206, 500015$. The fifth has 445 digits.

$$
a(5) = 442(10^{442}+961).
$$

The proof reduces the search to 736 exponent assignments. The [verifier](https://github.com/anandkulkarni/math/tree/main/A373348#verification) checks the search and a 52-step elliptic-curve primality certificate using only Python’s standard library. The conjecture about semiprimes remains open.

*December 16, 2026. Computational note. OpenAI Codex found the term, developed the proof, and wrote the verification code. The calculation was checked with exact arithmetic. The note has not been peer reviewed.*

## Discrete geometry

| Paper | PDF | LaTeX source | Verification | Data |
| --- | --- | --- | --- | --- |
| [Simple crossings on the Archimedean spiral](https://github.com/anandkulkarni/math/tree/main/A401498) | [PDF](A401498/A401498.pdf) | [TeX](A401498/A401498.tex) | [Python](A401498/verify_A401498.py) | [b-file](A401498/b401498.txt) |
| [Faces of spiral circles](https://github.com/anandkulkarni/math/tree/main/A401600) | [PDF](A401600/A401600.pdf) | [TeX](A401600/A401600.tex) · [Figure](A401600/face349.pdf) | [Python](A401600/verify_A401600.py) | [Certificates](A401600/faces.csv) |

**[OEIS A401498](https://oeis.org/A401498).** Every intersection in Scott R. Shannon’s spiral construction is a transverse crossing of exactly two circles. The proof works for any nonzero real algebraic angular step. A separate exact check verifies the determinant identities and reproduces the first 100 terms.

**[OEIS A401600](https://oeis.org/A401600).** A bounded face has twelve sides at $n=349$, and at least four digons coexist at $n=1176$. The verifier certifies nine faces by interval arithmetic. The global maxima remain undetermined by these examples.

*December 16, 2026. OpenAI Codex developed the proof, found the examples, and wrote both notes and verifiers. Both verifiers passed. Neither note has been formally verified or peer reviewed.*
