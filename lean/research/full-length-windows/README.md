# Separated digit windows with no gap in their total length

## Verified theorem

Let $K,L\in\mathbb N$, $L\ge3$, and $n=K+L\ge5$. There exists a $2n+1$ digit integer $x>10\,\mathrm{yangEven}(n)+6$ such that every digit in the upper $2n+2$ digits of $x^2$, the first $K$ digits of its lower $2n$ digits, and the last $L$ digits of its lower $2n$ digits lies in $\{6,7,8,9\}$. Leading zeroes are included when testing a block. The initial lower-block window is empty if $K=0$.

`YangOddZero.separated_windows_gap_zero` proves this assertion at the frozen conjecture’s lower bound $n\ge5$. The two checked lower-block windows contain $K+L=n$ digits altogether. The middle $n$ digits are still outside these checks. The earlier single-gap theorem covers $L=2$ when $n\ge K+L+1$. [Lean certificate](GapZero.lean) · [Earlier one-gap result](https://github.com/wanghuan-520/L4H-20261226-222140-DB06-YangLargestHighDigitSquares/tree/5f8fc9710e06eac068b0b3d4463320e8aa312640/lean/research/gap-one-windows) · [Frozen conjecture](https://github.com/lean4human/L4H-20261226-222140-DB06-YangLargestHighDigitSquares/blob/4e6295b1ea1a806d450bccac4edde3a60db50cd3/lean/targets/proposition/Target.lean)

## Construction

For a nonempty prefix, form $K-1$ digits of the pair $(p,z)$ using overlapping rational intervals. For $L=3$ the seed is $(123,0)$, the normalized square block is $m=37$, and the invariant interval is $[0.078,0.468]$. For $L\ge4$ the seed is $(121,0)$, the block is $m=36$, and the interval is $[0.068,0.467]$.

Write $r=10^{K-1}$, $R=10^L$, and $t=10rR$. Set $a=pR/2+q$, where $q$ is one of the two terminal offsets for the chosen block. When $L=3$, they are $63$ and $167$. When $L\ge4$, they are $(R+20)/60$ and $(R+2)/6$. The two terminal shifts act on the rational residual. In either case the last digit of $z$ can be chosen from $0,1,2,3$ so the final residual is in $(0,1]$. This gives the required quotient for the first $K$ lower-block digits.

Since $4\mid R$, adding $pR/2$ preserves the square modulo $R$. The terminal offsets produce tails `969` and `889` for $L=3$, and $78\ldots89$ and $88\ldots89$ for $L\ge4$. The value $20a-m-1$ concatenates the digits of $p$ with the padded terminal word determined by $q$. This yields the entire upper block by the digitwise nine’s complement. When $K=0$, the proof uses $a=6R+(R+20)/60$ directly.

## Boundary examples

The Lean kernel verifies each complete set of selected digit positions in these three cases.

| $K,L,n$ | $x$ | Upper block | Lower block |
| --- | ---: | ---: | ---: |
| $2,3,5$ | 99999384437 | 999987688777 | 8917806969 |
| $1,4,5$ | 99999394833 | 999987896696 | 6227097889 |
| $1,4,5$ | 99999393333 | 999987866696 | 8044848889 |

The final two rows exercise the two long-tail branches separately. The exact replay also constructs a witness for $K=L=100$.

## Reproduce

With Git, Python 3 and Elan installed, run these commands in this directory.

```sh
elan toolchain install leanprover/lean4:v4.35.0
lake exe cache get
sh verify.sh
```

The script checks the exact Lean release, nine locked dependency commits and the frozen target digest. It compiles both modules at trust zero, runs the independent Lean checker, and replays the rational prefix construction with exact arithmetic.

## Sources and rights

Yang posed the conjecture. AlyciaBHZ’s bounds and loning’s digit-block reduction supply the setting. The prior separated-window constructions supply the interval method and the square-block decomposition. Codex (GPT-6) developed the terminal choices and formalized this extension. [Conjecture at OEIS](https://oeis.org/A379603) · [AlyciaBHZ’s bounds](https://github.com/lean4human/L4H-20261226-222140-DB06-YangLargestHighDigitSquares/issues/2#issuecomment-8108832628) · [loning’s reduction](https://github.com/lean4human/L4H-20261226-222140-DB06-YangLargestHighDigitSquares/issues/2#issuecomment-8207288642)

The original material is under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The unchanged frozen target retains its [Apache-2.0 license](LICENSE-Apache-2.0).
