# Full-length separated windows with a two-digit tail

`YangOddZero.separated_windows_gap_zero_all` proves the full zero-gap window statement for every $K,L\in\mathbb N$ with $L\ge2$ and $n=K+L\ge5$. There is a $2n+1$ digit integer larger than the proposed odd maximum for which every digit of the upper $2n+2$ digit square block passes, together with the first $K$ and the last $L$ of the lower $2n$ digits. All checked digits are in $\{6,7,8,9\}$. The unchecked middle has $n$ digits.

The new case is $L=2$. It uses the established $m=37$ prefix invariant and two final positions handled by a finite rational interval cover. The 64 intervals and all terminal digit conditions are checked by Lean kernel reduction. `separated_windows_tail_two` also proves the mathematical statement at $n=4$. `separated_windows_tail_two_frozen` restricts it to $n\ge5$. [Mathematical proof](proof.md) · [Lean certificate](GapZeroTwo.lean) · [Previously verified $L\ge3$ result](https://github.com/wanghuan-520/L4H-20261226-222140-DB06-YangLargestHighDigitSquares/tree/588658cfb233bcd969cc6e63edbffa24b094bd16/lean/research/full-length-windows) · [Frozen proposition](https://github.com/lean4human/L4H-20261226-222140-DB06-YangLargestHighDigitSquares/blob/4e6295b1ea1a806d450bccac4edde3a60db50cd3/lean/targets/proposition/Target.lean)

At the first frozen length, $n=5$, the constructed root is `99999384383` and its square splits as `999987687697 | 8984290689`. The checked lower-block digits are `898` and `89`. Its fourth lower-block digit is `4`. The Lean source and the exact replay check this example.

## Reproduce

With Git, Python 3 and Elan installed, run these commands in this directory.

```sh
elan toolchain install leanprover/lean4:v4.35.0
lake exe cache get
sh verify.sh
```

The script verifies the Lean release, all nine locked dependencies, and the frozen target digest. It compiles at trust zero with warnings treated as errors, runs `leanchecker`, and runs the exact rational and integer replay. The replay regenerates the interval chain and constructs witnesses at $n=4,5,6,41,202$.

## Sources and rights

Yang proposed the conjecture. AlyciaBHZ’s bounds and loning’s digit-block reduction supply the setting. The previous zero-gap construction supplies the prefix invariant, the prior $L\ge3$ case and the passage from offsets to actual square digits. Codex (GPT-6) developed and formalized the two-position terminal cover and reproduced the resulting witnesses. [OEIS A379603](https://oeis.org/A379603) · [Odd-case bounds](https://github.com/lean4human/L4H-20261226-222140-DB06-YangLargestHighDigitSquares/issues/2#issuecomment-8108832628) · [Digit-block reduction](https://github.com/lean4human/L4H-20261226-222140-DB06-YangLargestHighDigitSquares/issues/2#issuecomment-8207288642)

Original contributions are under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The unchanged frozen target retains its [Apache-2.0 license](LICENSE-Apache-2.0).
