# Integer audit of the quartic mixed schedule

This independent implementation of the finite arithmetic in [mixed.tex](../mixed.tex) uses Python 3.9 or later and the standard library. It checks the stated schedule directly. It imports neither the discovery program nor the other audit. All commands run from the project root with Python assertions enabled.

For a quick check of the supplied transcript and matching on-disk certificate headers, run

```sh
python3 code/integer_mixed.py --log logs/verify-mixed.log
```

The result on 2026-12-29 was

```text
Checked 65664 three-block transfers and 16384 period increments per type
3262 exact matches by block count [(0, 8), (1, 30), (2, 38), (3, 398), (4, 2788)]
Transcript audit only. Determinants were not recomputed.
```

For fresh replay of the determinants and the integer audit in a single invocation, compile the portable C++17 checker and run

```sh
mkdir -p build
c++ -O3 -std=c++17 code/verify.cpp -o build/replay-int
python3 code/integer_mixed.py --verify build/replay-int
```

The second invocation reads every mixed certificate. It can take much longer. It uses the same cofactor and determinant checker as the main computation. See [verification.md](verification.md) for the exact arithmetic bounds.

## What this checks

- Reconstruct the polynomial counts from integer multiples of P, X and z. Enumerate the congruence windows of lengths 32 and 8 and compare the signed endpoint slacks.
- Derive the 33 square trace systems and the initial one-block and two-block systems, and check their exact orders.
- At each of the four three-block types in every dimension from 32 through 16447, compute every count, slack and strengthening explicitly. In dimensions 64 through 16447 also compare all seven entries with the next period, including the exact signed correction.
- Read each seed proposal from the replay data by dimension, free counts and slack. The proposed steps use the proportional splitting rule, implemented by integer division with nearest-even ties. The verifier requires the exact width sum, exact tag sums and a square replayed packet of the correct type for each summand. No property of the heuristic is assumed.
- Require equality of the computed inventory and the replayed inventory. Check each record's frame counts, block widths, order, row and column counts, nonzero residue and certificate header.

The infinite continuation is a mathematical argument in the periodicity lemma of [mixed.tex](../mixed.tex). This check covers the finite hypotheses. It adds no kernel-checked Lean theorem. The transcript mode also assumes the transcript is authentic. A fresh run avoids relying on the supplied transcript.
