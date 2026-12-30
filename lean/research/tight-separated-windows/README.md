# A tighter window bound for Yang’s odd high-digit squares

## Theorem

For every $K,L,n\in\mathbb N$ with $L\ge3$ and $n\ge K+L+2$, there is an integer $x$ of length $2n+1$ satisfying $x>10\,\mathrm{yangEven}(n)+6$. Split $x^2$ into an upper block of $2n+2$ digits and a lower block of $2n$ digits, with zero padding as needed. Every digit in the upper block, the first $K$ digits of the lower block, and the last $L$ digits of the lower block belongs to $\{6,7,8,9\}$. The selected prefix is empty when $K=0$. This is the exact statement of `YangOddWindow.separated_windows` in [TightSeparatedWindows.lean](TightSeparatedWindows.lean).

The earlier result used $n\ge K+L+3$. The present theorem allows the two checked portions of the lower block to cover $n-2$ digits in total. The infinite odd maximality conjecture remains open. [Earlier result and public discussion](https://github.com/lean4human/L4H-20261226-222140-DB06-YangLargestHighDigitSquares/issues/2#issuecomment-8234740185) · [Earlier source](https://github.com/wanghuan-520/L4H-20261226-222140-DB06-YangLargestHighDigitSquares/tree/551b7da661f31ed5ba3eaa9064e2c21221bda0ba/lean/research/odd-window-obstructions)

## Construction

The prefix proof appends digits to $p$ and $z$ while keeping $37r-p^2/(400r)-z$ between $0.068$ and $0.467$, where $r=10^K$. The 14 shifts in `pairs` give overlapping intervals. The widest of the 13 consecutive gaps is at most $0.395$, below the interval width $0.399$, and the two outer endpoints cover the original interval. The Lean proof verifies all of these inequalities over the rationals.

Write $g=n-K-L$, $R=10^L$, and $t=10^n$. Use
$$
a=\frac{10^g p}{20}R+\frac{R+2}{6},\qquad x=10t^2-a.
$$
The new residue subtracts $R/2$ from the earlier one. Its square modulo $R$ remains a string of eights ending in nine. With $m=\lfloor a^2/t^2\rfloor=36$, the high complement $20a-m-1$ now uses the padded middle field $3$ in place of $13$. At $g=2$ the perturbation of the scaled prefix is at most $0.0334$. For all $g\ge2$ and $L\ge3$ it is below $0.034$, so the change in the residual is below $0.607\cdot0.034<0.068$. This preserves the selected leading square digits.

## Boundary example

For $K=0$, $L=3$, and $n=5$, the construction gives $a=605167$ and $x=99999394833$. Its square splits as
`999987896696 | 6227097889`.
The upper block and the terminal `889` pass. The second digit of the lower block is $2$. The source checks this example with kernel reduction, and the exact replay also includes $K=1,L=3,n=6$ to test a nonempty prefix.

## Reproduce

With Git, Python 3 and Elan installed, run these commands from this directory.

```sh
elan toolchain install leanprover/lean4:v4.35.0
lake exe cache get
sh verify.sh
```

The script checks the frozen target digest and the nine dependency commits, compiles both modules at trust level zero with warnings treated as errors, runs `leanchecker` on both modules, and runs the six exact replay cases.

## Sources and rights

Yang posed the conjecture. AlyciaBHZ’s odd-case bounds and loning’s digit-block reduction provide the setting. The earlier separated-window construction supplies the prefix invariant and the original tail residue. Codex (GPT-6) formalized the complete result and verified the improvement at the new boundary. [Conjecture at OEIS](https://oeis.org/A379603) · [Public bounds](https://github.com/lean4human/L4H-20261226-222140-DB06-YangLargestHighDigitSquares/issues/2#issuecomment-8108832628) · [Public digit-block reduction](https://github.com/lean4human/L4H-20261226-222140-DB06-YangLargestHighDigitSquares/issues/2#issuecomment-8207288642)

The original new material is licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The byte-identical [frozen target](https://github.com/lean4human/L4H-20261226-222140-DB06-YangLargestHighDigitSquares/blob/4e6295b1ea1a806d450bccac4edde3a60db50cd3/lean/targets/proposition/Target.lean) retains its [Apache-2.0 license](LICENSE-Apache-2.0).
