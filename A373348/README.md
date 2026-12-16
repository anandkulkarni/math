# The fifth term of OEIS A373348

[Proof (PDF)](A373348.pdf) · [LaTeX source](A373348.tex) · [Python verifier](verify_A373348.py) · [Five-term data file](b373348.txt)

[OEIS A373348](https://oeis.org/A373348), introduced by Jon E. Schoenfield, asks for squarefree integers $k$ for which some multiple has exactly $k$ digits in base ten and exactly $k$ positive divisors. A computer-assisted proof gives the following first five terms.

$$
1,\quad 11,\quad 206,\quad 500015,\quad 442(10^{442}+961).
$$

## A witness for the fifth term

Let $P=10^{442}+961$ and $k=442P$. The verifier certifies that $P$ is prime. Since $442=2\cdot13\cdot17$, the integer

$$
M=2^{12}\cdot13\cdot17^{16}\cdot P^{P-1}
$$

is a multiple of $k$. Its number of divisors is $13\cdot2\cdot17\cdot P=k$. Exact rational bounds give

$$
0.58949 < M/10^k < 0.58950,
$$

so $M$ has exactly $k$ decimal digits.

## Why it is fifth

Write a candidate as $k=rP$, with $P$ its largest prime factor. Because $k$ is squarefree, the exponents in the witness, each increased by one, must permute the prime factors of $k$. The digit count forces the exponent on $P$ to be $P-1$ and gives $P>10^r/2$. Any earlier term greater than one must therefore have $r\le442$.

The exhaustive check covers 270 squarefree cofactors and 736 exponent assignments. It finds 1,698 assignment and offset pairs in the digit range. Small divisors eliminate 1,545 pairs, and Fermat witnesses eliminate another 149. The four remaining pairs give the terms greater than one above.

The fifth term has four prime factors, so the separate conjecture that 206 and 500015 are the only semiprime terms remains open.

## Verification

From this directory, run the following command with Python 3.9 or later. The script uses only the standard library and includes the 52-step elliptic-curve primality certificate.

```sh
python3 verify_A373348.py
```

A successful run ends with

```text
Verified first five terms: 1, 11, 206, 500015, 442*(10^442+961)
```

To rebuild the [two-page note](A373348.pdf), run `pdflatex A373348.tex` with a standard TeX Live installation or `tectonic A373348.tex`.

## Sources and method

- [Jon E. Schoenfield, OEIS A373348](https://oeis.org/A373348), June 1, 2024.
- [Notes by smacarth and mkieffer1107 on the semiprime case](https://lefttosolve.com/p/oeis-a373348/agent.txt), November 29, 2026.

This result was developed with OpenAI Codex, which carried out the search, wrote the note and verifier, and checked the prime certificate with a second implementation. The PDF explains the mathematical reduction behind the computation. The data file gives the five terms in OEIS b-file format.
