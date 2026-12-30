# A family passing separated prefix and tail tests

Use the notation of Lean4Human DB06 issue #2. Put $t=10^n$, $x=10t^2-a$, $m=\lfloor a^2/t^2\rfloor$ and $B=20a-m-1$. The square block is $a^2\bmod t^2$ padded to $2n$ digits.

For every $n\ge23$, the offset below gives an integer $x$ of length $2n+1$ above the proposed odd maximum. Every digit of $B$ belongs to $\{0,1,2,3\}$. The first 20 digits of the square block and its last $n-20$ digits belong to $\{6,7,8,9\}$. Digit 21 from the beginning of that block is zero, so the family fails admissibility.

$$
R=10^{n-20},\qquad h=516505555505155015655,\qquad
u=3h+2=1549516666515465046967,\qquad
a=hR+\frac{2R+1}{3}.
$$

Because $R\equiv1\bmod 9$, the division by three is exact and $3a=uR+1$. The constants give $15\cdot10^{20}<u<18\cdot10^{20}-1$, so $5t<a<6t$. The proposed offset is $(50t-8)/3$, because $t\equiv1\bmod3$. This exceeds $6t$. Also $x>10t^2-6t\ge t^2$ for $t\ge1$, and positivity of $a$ gives $x<10t^2$.

Put $C=26677798886768876869970$ and $D=9\cdot10^{19}$. Direct integer arithmetic gives

$$
u^2-CD=82718688691515899089,\qquad
(C+1)D-u^2=7281311308484100911.
$$

Since $R\ge1000$, the latter margin times $R$ exceeds $2u+1$. Therefore

$$
CDR^2\le(uR+1)^2<(C+1)DR^2.
$$

Dividing by $9$ and taking integer quotients yields

$$
\left\lfloor\frac{a^2}{10^{2n-21}}\right\rfloor=C.
$$

Taking the quotient by $10^{21}$ gives $m=26$. The last 21 digits of $C$ are $677798886768876869970$. The leading 20 of these digits pass, and the following zero fails. Because $x^2\equiv a^2\bmod t^2$, the zero is also a digit of $x^2$ at position $2n-21$ counted from the units position.

The complement splits exactly as

$$
B=(20h+13)R+(R-1)/3-20.
$$

Here $20h+13=10330111110103100313113$. The low block is a string of threes ending in $313$, with total length $n-20$. For the square tail, $u\equiv8\bmod9$, so $u^2R+2u-8\equiv0\bmod9$. The identity

$$
a^2=R\cdot\frac{u^2R+2u-8}{9}+\frac{8R+1}{9}
$$

then gives a remainder with $n-20$ digits, a string of eights ending in $9$.

The family shows that even combining the full complement test with these two square-block tests leaves candidates for every $n\ge23$. Each member fails a digit test in the middle block examined by the search in issue #2.

Run python3 joint-family-replay.py from this directory to check the boundary $n=23$, its successor, and $n=41,42,65$ with exact integer arithmetic.
