# The two-digit tail at zero gap

For every $n\ge4$, put $K=n-2$, $L=2$. There exists an integer $x$ with $2n+1$ digits that exceeds the proposed value $10\,\mathrm{yangEven}(n)+6$. Its square passes the entire upper block of $2n+2$ digits, the first $K$ digits of the lower block of $2n$ digits and the last two digits of the lower block. Each checked digit lies in $\{6,7,8,9\}$. The frozen conjecture’s range is $n\ge5$.

Use the $m=37$ prefix induction from the preceding zero-gap proof for $k=K-2=n-4$ steps. Its output is a pair $p,z$ of numbers with digits in $\{0,1,2,3\}$. For $r=10^k$, its guarantees are
$$
z<r,\qquad 123r\le p,\qquad 3p+1\le370r,\qquad
c=38r-\frac{p^2}{400r}-z\in[0.078,0.468].
$$
This induction starts at $(123,0)$ and appends a pair selected from the 14 ordered shifts using the interval overlap calculation. The same Lean source contains the induction.

For the last two choices, let
$$
Q=\{13,17,63,67,113,117,163,167\},\qquad
\mathcal E=\{10d+e:d,e\in\{0,1,2,3\}\}.
$$
With $q\in Q$ and $E\in\mathcal E$ chosen below, define
$$
t=10^n=10000r,\qquad a=500p+q,\qquad Z=100z+E,
\qquad x=10t^2-a.
$$
Then
$$
\frac{a^2}{10^{n+2}}=
100\frac{p^2}{400r}+\delta_q,\qquad
\delta_q=\frac{1000pq+q^2}{10^6r}.
$$
The bounds on $p$ and $r\ge1$ give
$$
\frac{123q}{1000}\le \delta_q\le \frac{370q}{3000}+\frac{q^2}{10^6}.
$$

For each $(q,E)$ form the interval
$$
I_{q,E}=\left(\frac{370q}{3000}+\frac{q^2}{10^6}+E,
              \frac{123q}{1000}+E+1\right].
$$
The 64 rows in the Lean definition `chainRows` cover $[39/5,234/5]$. The first lower endpoint is $7773969/10^6<39/5$ and the last upper endpoint is $46899/1000\ge234/5$. For every successive pair the new left endpoint is at most the preceding right endpoint. The largest signed gap is $-298693/3000000$. The exact replay generates the same chain by extending coverage as far right as possible at each step. Lean uses its kernel to check all interval comparisons and the finite digit conditions.

Choose a row with $100c\in I_{q,E}$. The interval bounds imply
$$
0<100c-\delta_q-E\le1.
$$
As $Z<100r=10^K$, taking the floor yields
$$
\left\lfloor\frac{a^2}{10^{n+2}}\right\rfloor
=38\cdot10^K-1-Z=37\cdot10^K+(10^K-1-Z).
$$
The quotient by $10^K$ is $37$, so $m=37$. The $K$ digits of $10^K-1-Z$ are the nine’s complement of the padded $Z$, and therefore all pass.

The upper complement is $20a-38=10000p+(20q-38)$. The possible padded last four digits are
$$
0222,\ 0302,\ 1222,\ 1302,\ 2222,\ 2302,\ 3222,\ 3302.
$$
Thus the upper block passes. As $100\mid500p$, the final two square digits are those of $q^2$, which are $69$ or $89$. The quotient $m=37$ gives $0<a<7t$. Therefore $x$ has the stated length and exceeds the proposed root, whose offset from $10t^2$ exceeds $7t$.

At $n=5$ the exact construction gives $q=117$, $E=01$ and $x=99999384383$. Its square splits as `999987687697 | 8984290689`. The first three and last two digits of the lower block pass. Its fourth lower digit is $4$. This makes the constructed root inadmissible for the full conjecture.
