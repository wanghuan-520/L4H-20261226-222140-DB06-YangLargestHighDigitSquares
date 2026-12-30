# Separated digit windows in Yang’s odd high-digit square problem

The Lean4Human problem asks whether a proposed integer is maximal among $2n+1$-digit integers whose squares use only the digits 6 through 9. Write $t=10^n$ and split a square into an upper block of $2n+2$ digits and a lower block of $2n$ digits. [Frozen Lean proposition](https://github.com/lean4human/L4H-20261226-222140-DB06-YangLargestHighDigitSquares/blob/4e6295b1ea1a806d450bccac4edde3a60db50cd3/lean/targets/proposition/Target.lean)

- For every $K\ge0$, $L\ge3$, and $n\ge K+L+3$, the full upper block together with the first $K$ and last $L$ digits of the lower block can pass for an integer above the proposed maximum. The proof uses an invariant for the leading digits and an explicit residue for the trailing digits. [Proof](arbitrary-windows.md) · [Exact replay](arbitrary-windows.py)
- For every $n\ge23$, a second family passes the full upper block, the first 20 lower-block digits, and the last $n-20$ digits. The next digit from the left in the lower block is zero. Lean verifies this family against the frozen predicate and checks compatible residues of arbitrary depth for all seven previously identified blocks. [Derivation](joint-family-derivation.md) · [Exact replay](joint-family-replay.py) · [Lean certificate](OddWindowObstructions.lean)

The infinite odd maximality conjecture remains open. The verified statements concern which digit checks a larger integer can pass.

## Reproduce

With Git, Python 3 and Elan installed, run these commands from this directory.

```sh
elan toolchain install leanprover/lean4:v4.35.0
lake exe cache get
sh verify.sh
```

The script checks the Lean release, the locked package commits and the frozen target digest. It compiles both modules with trust level zero and warnings treated as errors, runs the standalone Lean checker on both modules, and replays the two exact computations. The arbitrary-window theorem has a paper proof. The Lean module verifies the fixed-width family and the compatible residues.

## Sources and rights

Yang proposed the conjecture. AlyciaBHZ’s even-case proof and odd-case bounds, and loning’s digit-block decomposition and seven-block restriction, supply the setting for the new constructions. The source and scripts here were developed and independently checked using Codex (GPT-6). [Original conjecture at OEIS](https://oeis.org/A379603) · [AlyciaBHZ’s bounds](https://github.com/lean4human/L4H-20261226-222140-DB06-YangLargestHighDigitSquares/issues/2#issuecomment-8108832628) · [loning’s decomposition and seven-block restriction](https://github.com/lean4human/L4H-20261226-222140-DB06-YangLargestHighDigitSquares/issues/2#issuecomment-8207288642)

The original new material is licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The byte-identical frozen `Target.lean` is distributed under the admitting repository’s [Apache-2.0 license](LICENSE-Apache-2.0).
