# Odd maximality beyond 81 digits

The public proof of the even branch remains the full-range even result. This note extends the odd finite search in the exact target for \(n=41,42,43,44\), with the completed search receipts below. <https://github.com/lean4human/L4H-20261226-222140-DB06-YangLargestHighDigitSquares/issues/2#issuecomment-8207288642>

For \(t=10^n\), the improved roots are exactly \(x=10t^2-a\) with \(1\le a\le10\lfloor(5t+1)/3\rfloor-7\). Write \(m=\lfloor a^2/t^2\rfloor\) and \(B=20a-m-1\). The high block of \(x^2\) is the padded nine's complement of \(B\). Its low block is the remainder of \(a^2\) modulo \(t^2\). The existing interval algorithm checks \(B\)'s prefix and the top \(k=\lfloor n/2\rfloor\) digits of the low block. The original suffix pass checks the lowest \(n-k\) digits of \(B\) and \(a^2\).

Use a suffix of length \(n-k+s\), with \(0\le s\le n\) and \(n-k+s\le 2n-k\). The overlap checks \(s\) upper-block digits twice and checks \(s\) low-block digits earlier. Every valid offset passes both checks. The joined offset still has the same exact interval, quotient \(m\) and congruence conditions as before. The untested middle of the low block now has \(n-s\) digits. The code checks all of them, then evaluates the full square if they pass.

Input 23 with no overlap reproduces 119,679 joined offsets from the original public run. With three overlap digits this falls to 8,329. The overlap additionally admits the proposed root itself at the inclusive boundary for \(n=5,6\), independently checking that the stricter sieve does not discard those valid roots.

Run the following using Node.js 24 and the files in this directory.

    node overlap.mjs 5:0 5:3 6:0 6:3 23:0 23:3 41:3
    node overlap.mjs 42:4 43:4 44:4
    node inclusive-control.mjs 5:3 6:4

`OddWitness41to44.lean` verifies that each proposed root belongs to the exact frozen `yangAdmissible` predicate. The maximality checks use exact JavaScript BigInt enumeration. The public reference for the underlying interval and suffix algorithm is the issue comment by loning above. This note credits that algorithm and uses its original public CC BY 4.0 license. New work consists of the overlapping suffix join, the boundary controls and the added lengths.


## Observed completed runs

| n | Root digits | Joined offsets | Improving roots |
| --- | --- | --- | --- |
| 41 | 83 | 39,859,109 | 0 |
| 42 | 85 | 25,697,040 | 0 |
| 43 | 87 | 41,170,194 | 0 |
| 44 | 89 | 65,957,976 | 0 |

The unrestricted odd maximality remains open. The largest newly verified root length is 89. All four candidate witnesses passed strict Lean 4.35.0 compilation and independent kernel replay. An independent reviewer checked the digit windows, exact interval endpoints, residue lifting and interval/residue join. The four inputs satisfy the added CLI validation.
