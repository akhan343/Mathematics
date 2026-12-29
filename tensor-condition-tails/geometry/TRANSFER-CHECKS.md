# Checks for the repeated-row construction

The proof in [transfer.tex](transfer.tex) is a conventional real linear algebra proof. The tests below exercise the construction at finite parameters. They are independent of the analytic argument, and they do not establish generic identifiability. They use Bash and the Python standard library, tested with Python 3.15.2 on 2026-12-29.

Run from the project directory.

~~~sh
bash geometry/replay.sh | diff -u geometry/replay.jsonl -
python3 geometry/make_plan.py 10000 10000 10000 | python3 geometry/check_plan.py
python3 geometry/check_moves.py
~~~

The first command should give an empty diff. Use Bash with pipefail to propagate the exit status of the generator.

## Integer construction

[make_plan.py](make_plan.py) takes the three integers P, Q, n, in that order, for the format 2 × P × Q × n. The coefficient mode is n. It always uses the upper rank from the dimension count. The intermediate JSON lists labels and repeated-row pairs per slot, with slots numbered from zero. Slots 0 and 1 receive the collision. Each delivery records a sender, a recipient and a number of labels. All repeated-row labels of a sender go to its largest delivery, and the other labels can fill deliveries in any order.

[check_plan.py](check_plan.py) independently checks the dimension counts from the initial per-column tangent contributions, all centre lines and the incoming labels. It checks the supply and demand, the recipient for all repeated-row labels, and the room for the coordinate witnesses. It does not reconstruct or trust the cyclic interval order. The recorded eight examples include the two extreme values in the allowed floor inequality, an exactly filled ambient space, and a case with 500 slots. For the format 2 × 10000 × 10000 × 10000 the arithmetic replay uses 66,668,888 labels. No matrix of that size is built.

## Matrix tests

[check_moves.py](check_moves.py) builds the actual ordinary tangent spaces of a single sender and its lifts into several recipient slots for five small examples. It uses binary vectors (1, s+1) with zero-based labels, coordinate columns and disjoint pairs of equal rows. Paired labels use the recipient in slot 1, and the remaining labels use a cyclic choice. Coordinate columns make the *full* ordinary tangent matrix a direct sum over the column index. Sparse elimination modulo 1009 compares three ranks.

* The unperturbed coefficient vectors all lie in slot zero.
* Adding the predicted limiting vectors should increase rank by the product of the number of pairs and the number of labels.
* Perturbing with t = 7 and omitting the predicted vectors should reach the same rank.

The field computations give exact lower bounds over the rationals for these sampled matrices. In the largest example, 20 pairs among 51 labels move 1,020 dimensions. The test does not include the two distinguished labels, whose independence in the proof is a separate argument.

## Proof review

The labels in the two special slots have no repeated rows. In the limit, the first-order directions in slot a and the direction w in the mixed block supply the missing second derivative in slot a. The cubic supplies the second derivative in the projection to slot c, so any residual part in slot a is immaterial. All lifted vectors are polynomial after their indicated cancellations.

The separate coordinate tests per recipient can use different specializations of the ordinary labels. A finite collection of nonzero polynomial minors can be imposed simultaneously over the reals. Binary row and column data for the distinguished point and direction can stay fixed throughout. Several unpaired centres from one sender may use one extra row in a recipient test. Independence of the sender's own rows is checked on its own open set. No claim requires this particular coordinate specialization to work in every slot.

The numerical cutoff, the floor bounds and the bound on n are sufficient conditions for the construction. They are not necessary conditions. In particular the proof provides no obstruction in the omitted range and no argument for arbitrary order or general three-way formats.

## Lean scope

[Rows.lean](../lean/TR05/Rows.lean) uses a zero-based coordinate description with four index types. J indexes single labels, K the disjoint pairs, L unused rows, and H unused columns. In particular there are l = |J| + 2 |K| labels, P = |J| + |K| + |L| rows, and Q = l + |H| columns. The binary vectors are (1, x_s) for an injective real slope function on labels. Each centre has its own coordinate column and the rows of the two members of a pair agree. Tangent generators lie in individual matrix cells because every factor except the coefficient and binary factors is a coordinate vector.

* `tangentSum_rank` gives dimension l(P+Q) − l|K| for the matrix pencil tangent sum.
* `limits_rank` compares the dimension of the span of continuously lifted vectors with the rank at sufficiently small nonzero parameters. It works in any finite-dimensional real normed space.
* `delivery` proves the transferred line exists in every paired row and occupied column, with slope different from the centre when this is the centre cell.
* `donor_rank` gives rank at least l(P+Q+n−1) for the entire perturbed single sender, using an n-element coefficient index type. The common target of the paired labels and all other targets are assumed distinct from the donor. Different labels may choose the same target. The definition `donor` uses the product of the explicitly generated cell spans, including variations of the coefficient vector. It does not refer to the TR-06 library's tangent definitions.

The last theorem concerns one sender. It does not combine several senders, include the distinguished cubic block, formalize the interval matching, or infer divergence of the original expectation by itself.
