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
