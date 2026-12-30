# Arbitrarily long separated windows for DB06

For all integers $K\ge0$, $L\ge3$, $n\ge K+L+3$, there is an integer $x$ of length $2n+1$ exceeding $10\,\mathrm{yangEven}(n)+6$ whose square passes the entire upper block, the first $K$ digits of the lower block, and the last $L$ digits. Both blocks are padded to their respective lengths $2n+2$ and $2n$. The construction uses $m=36$. The middle digits remain to be tested.

## Prefix construction

At depth $j$, write $r=10^j$. Start with $p=121,z=0$ and append one digit from $\{0,1,2,3\}$ to each at every step. Maintain
$$
c=37r-\frac{p^2}{400r}-z\in[0.068,0.467].
$$
Initially $c=159/400$. For digits $d,e$ the new state has $p'=10p+d$, $z'=10z+e$ and
$$
c'=10c-A_d-e,\qquad A_d=\frac{20pd+d^2}{4000r}.
$$
Since $121\le p/r\le121+(1-1/r)/3$, the consecutive differences of $A_d$ lie in $[0.605,0.607]$. Indeed each is $(20p+2d+1)/(4000r)$ for $d=0,1,2$.

Take the following pairs $(d,e)$ in order.
$$
(1,0),(0,1),(2,0),(1,1),(3,0),(0,2),(2,1),
(1,2),(3,1),(0,3),(2,2),(1,3),(3,2),(2,3).
$$
The shifts $A_d+e$ are increasing. Consecutive differences have the forms $1-\delta$, $\delta_1+\delta_2-1$, or $2-\delta_1-\delta_2-\delta_3$, where each $\delta$ is a consecutive difference of the $A_d$. These lie respectively in $[0.393,0.395]$, $[0.210,0.214]$, and $[0.179,0.185]$. All are at most $0.399$, the interval width. The first shift is at most $0.607<9\cdot0.068$, and the last is at least $4.210>9\cdot0.467$. Thus the intervals
$$
[(A_d+e+0.068)/10,(A_d+e+0.467)/10]
$$
overlap consecutively and cover $[0.068,0.467]$. A permissible child always exists. This proves the prefix construction for all depths by induction.

## Integer realization

Use the state at depth $K$, so $r=10^K$. Put $g=n-K-L$, $R=10^L$, $t=10^n$, and
$$
a=\frac{10^g p}{20}R+\frac{2R+1}{3},\qquad x=10t^2-a.
$$
Both terms of $a$ are integers. Write $20ra/t=p+v$, where
$$
v=\frac{40R+20}{3R\,10^g}\in(0,0.014).
$$
In particular $6t<a<7t$, so $t^2<x<10t^2$. The proposed offset $(50t-8)/3$ is larger than $7t$ for $t\ge10$, giving the required strict comparison.

The state changes under this perturbation by
$$
37r-\frac{ra^2}{t^2}-z
=c-\frac{(2p+v)v}{400r}\in(0,1),
$$
since $(2p+v)/(400r)<0.607$. Therefore
$$
\left\lfloor\frac{ra^2}{t^2}\right\rfloor=37r-1-z
=36r+(r-1-z).
$$
Here $0\le z<r$, so $m=\lfloor a^2/t^2\rfloor=36$. The $K$ digits of $r-1-z$ are the digitwise nine's complement of the padded $z$, hence belong to $\{6,7,8,9\}$. This includes the empty prefix $K=0$.

The high complement is
$$
B=20a-37=(10^g p+13)R+(R-1)/3-30.
$$
The prefix $p$ is followed by the $g$-digit padded $13$, then a string of threes ending in $303$. Thus all digits of $B$ are at most three. The bounds $6t<a<7t$ and $t\ge10$ give $0<B<140t<100t^2$, so padding $B$ to $2n+2$ digits is valid. Since
$$
x^2=(100t^2-1-B)t^2+(a^2\bmod t^2),
$$
the upper block is the padded nine's complement of $B$. Finally $9a^2\equiv1\bmod R$ and $\gcd(9,R)=1$, so $a^2\bmod R=(8R+1)/9$, a string of eights ending in nine. This verifies the last $L$ digits.

The result applies to windows of total length $n-3$, with either window arbitrarily large. The test in DB06 issue #2 additionally checks middle digits. The companion script arbitrary-windows.py checks the construction with exact fractions and integer arithmetic, including $K=20,L=18,n=41$, where the first failing lower-block digit is number 21 from the left.
