# Yang odd maximality through 89 digits

The finite search verifies that the proposed odd roots are maximal for n=41 through n=44, for root lengths 83, 85, 87 and 89. The certificate `frozenOddCandidate` checks the four candidate roots against the frozen Lean target's admissibility predicate. The maximality calculation uses exact JavaScript BigInt enumeration. [Coverage argument and observed counts](odd-extension.md) · [Frozen target](https://github.com/lean4human/L4H-20261226-222140-DB06-YangLargestHighDigitSquares/blob/4e6295b1ea1a806d450bccac4edde3a60db50cd3/lean/targets/proposition/Target.lean)

With Elan, Git, Python 3 and Node.js 24 installed, run the following from this directory.

```sh
elan toolchain install leanprover/lean4:v4.35.0
lake exe cache get
sh verify.sh
node overlap.mjs 5:0 5:3 6:0 6:3 23:0 23:3 41:3
node overlap.mjs 42:4 43:4 44:4
node inclusive-control.mjs 5:3 6:4
```

The Lean script checks the exact target hash and every pinned dependency revision, compiles with trust zero and warnings treated as errors, and runs leanchecker. The large JavaScript cases took about 224 seconds total on the verification machine. Each new length completed with an empty list of improving roots. The general odd case remains open.

The interval and suffix search adapts loning's [public CC BY 4.0 replay through 81 digits](https://github.com/lean4human/L4H-20261226-222140-DB06-YangLargestHighDigitSquares/issues/2#issuecomment-8207288642). Codex (GPT-6) prepared and independently audited the overlapping join, ran the new searches and checked the candidate witnesses. The original new material is licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The unchanged Target.lean retains the admitting repository's license.
