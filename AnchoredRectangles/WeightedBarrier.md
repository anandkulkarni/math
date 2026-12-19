# The sharp weighted chain bound fails for mountains

Let $F(s)$ be the maximum absolute packed area in $[0,s]\times[0,1]$ for a common point set containing the origin, and $E(s)=2F(s)-s$. The weighted chain theorem for widths $1$ and $W=1+d$ implies
$$
E(1)+\mu E(W)\ge \mu d-d^2(1-\sqrt{1-\mu})^2
\quad\text{when }0<\mu<1,\quad \sqrt{1-\mu}\ge d/W .
$$
The following counterexample to extending this estimate has increasing heights followed by a single descent. It leaves both the unweighted theorem and the half-area conjecture open for general configurations.

Take $d=1/4$, $\mu=9/25$, $a=1/20$, $N=1000$. Besides the origin use the anchors
$$
(t_j,t_j),\qquad t_j=a+(1-a)j/N,\qquad 0\le j<N,
$$
and one final anchor $(1,a/W)=(1,1/25)$.

The largest empty rectangle rooted at the origin has area $a$ in both windows. Indeed a rectangle of width greater than $a$ has height at most $a$, and one of width greater than one has height at most $a/W$. In the smaller window each diagonal anchor contributes at most $(1-a)(1-t_j)/N$, since it must avoid the next one. For the final diagonal anchor the same bound is its entire remaining quadrant. This argument also bounds the total area contributed to the smaller window by all nonorigin rectangles of the larger window. To the right of $x=1$, every nonorigin rectangle is above height $a/W$. Vertical strips achieve all these upper bounds at once. Therefore
$$
E(1)=a^2+(1-a)^2/N,\qquad E(W)=E(1)+d(1-2a/W).
$$
The weighted sum is $0.0874274$, strictly below $0.0875$, the sharp chain lower bound. Scaling x by $4/5$ puts the example in the unit square. The smaller window may exclude the last anchor, which has no positive area there. Moving that anchor to $(1+10^{-4},a/W)$ increases the upper bound on the origin contribution in the larger window by at most $10^{-4}a$, with every other upper bound unchanged. This also gives a strict counterexample.

## A necessary penalty at small separations

More generally, replace the last point by $M$ anchors
$$
(x_i,a/x_{i+1}),\qquad x_i=1+di/M,\qquad 0\le i<M.
$$
The same argument works since for $x_i<x\le x_{i+1}$ every nonorigin rectangle crossing x has lower height at least $a/x_{i+1}$, and any origin rectangle of that width has height at most $a/x_{i+1}$. The exact weighted sum tends, as $N,M\to\infty$, to
$$
\mu d+(1+\mu)a^2-2\mu a\log(1+d).
$$
For $a=\mu\log(1+d)/(1+\mu)<1$ this is
$$\mu d-\frac{\mu^2}{1+\mu}\log^2(1+d).$$
Thus any uniform lower bound of the form $\mu d-C(\mu)d^2+o(d^2)$ must have $C(\mu)\ge\mu^2/(1+\mu)$. This exceeds the chain coefficient $(1-\sqrt{1-\mu})^2$ precisely for $0<\mu<\sqrt 3/2$. In that range even the one-descent examples $M=1$ force the same asymptotic penalty since $d/(1+d)\sim d$.
