# Separated digit windows with a single-place gap

## Result

Let $K,L,n\in\mathbb N$ satisfy $L\ge2$ and $n\ge K+L+1$. There is an integer $x$ with $2n+1$ digits and $x>10\,\mathrm{yangEven}(n)+6$. Split $x^2$ into an upper block of $2n+2$ digits and a lower block of $2n$ digits, padded with zeroes as needed. All upper-block digits and the first $K$ and last $L$ lower-block digits are in $\{6,7,8,9\}$.

`YangOddWindow.separated_windows_frozen` states the result for the frozen problem’s range $n\ge5$. The more general `YangOddWindow.separated_windows` also covers the smaller mathematical instances allowed by $n\ge K+L+1$. The conjecture still requires excluding candidates using the digits in between. [Lean source](GapOne.lean) · [Prior two-place result](https://github.com/wanghuan-520/L4H-20261226-222140-DB06-YangLargestHighDigitSquares/tree/1e37061dbd24cba48dd481aa17f32a0ee2123b89/lean/research/tight-separated-windows) · [Original separated-window discussion](https://github.com/lean4human/L4H-20261226-222140-DB06-YangLargestHighDigitSquares/issues/2#issuecomment-8234740185)

## Last-digit adjustment

At depth $K$, the rational prefix construction gives integers $p,z$ whose digits are in $\{0,1,2,3\}$ and residual $c=37r-p^2/(400r)-z\in[0.068,0.467]$, where $r=10^K$. The selected digit pairs omit $(0,0)$, so at least one of $p,z$ ends in a positive digit. The initial pair $(121,0)$ also has this property.

Put $g=n-K-L$, $G=10^g$, and $R=10^L$. The offset $a=GpR/20+(R+2)/6$ perturbs the scaled prefix by
$$
v=\frac{10R+20}{3RG}\in(0,0.34].
$$
If the resulting residual is positive, use the pair unchanged. Otherwise decrement $p$ if its last digit is positive, or decrement $z$ if the last digit of $p$ is zero. The digits remain valid because the decrement needs no borrow. In the first repair, the error of the original state was at most the correction from $v$, which implies a repaired residual at most $0.607$. In the second, the residual increases by one, and the correction before repair is less than $0.607\cdot0.34$. In each case the repaired residual is in $(0,1]$, the exact interval needed for the floor quotient.

For the adjusted $p$, the offset term $GpR/20$ is a multiple of $R/2$. Since $4$ divides $R$, adding that term leaves the square unchanged modulo $R$. The upper complement begins with $Gp+3$, which adds a padded $3$ after $p$. Its tail ends in $03$, while the square tail ends in $89$. The last two digits suffice when $L=2$.

## Boundary controls

At $K=0,L=2,n=3$, the root is $9993933$. Its square splits as `99878696 | 808489`. The upper block and tail `89` pass, while the second lower-block digit is zero. Lean checks this boundary directly with kernel reduction.

At $K=20,L=20,n=41$, the first failing lower-block digit is the 21st from the left. The replay also exercises an unchanged pair, a decrement of $p$, and a decrement of $z$.

## Reproduce

With Git, Python 3 and Elan installed, run these commands in this directory.

```sh
elan toolchain install leanprover/lean4:v4.35.0
lake exe cache get
sh verify.sh
```

The script checks the locked dependencies and frozen target digest, compiles the Lean modules at trust zero with warnings treated as errors, runs `leanchecker` on both modules, and executes the exact rational and integer replay.

## Sources and rights

Yang posed the conjecture. AlyciaBHZ’s bounds and loning’s digit-block reduction established the setting. The earlier separated-window result supplied the interval method. Codex (GPT-6) developed the final-digit adjustment, formalized the result, and replayed the boundary and repair cases. [Conjecture at OEIS](https://oeis.org/A379603) · [AlyciaBHZ’s bounds](https://github.com/lean4human/L4H-20261226-222140-DB06-YangLargestHighDigitSquares/issues/2#issuecomment-8108832628) · [loning’s reduction](https://github.com/lean4human/L4H-20261226-222140-DB06-YangLargestHighDigitSquares/issues/2#issuecomment-8207288642)

The original material is available under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The unchanged [frozen target](https://github.com/lean4human/L4H-20261226-222140-DB06-YangLargestHighDigitSquares/blob/4e6295b1ea1a806d450bccac4edde3a60db50cd3/lean/targets/proposition/Target.lean) retains its [Apache-2.0 license](LICENSE-Apache-2.0).
