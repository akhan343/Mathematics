# Mixed interpolation research log

Research date 2026-12-29, America/New_York. The main mathematical argument is in [mixed.tex](../mixed.tex). The Python count arithmetic and C++ determinants are external computations. They do not by themselves give a Lean proof.

## Motivation and unsuccessful routes

* The ordinary degree-four count has a cubic quotient P with periodic fractional part. An eight-coordinate cut changes the quotient by a quadratic with denominator 64. Repeatedly rounding that increment on the same side introduces a linear discrepancy. Requiring P(n+k)−P(n) to be integral for all n gives a much larger step. Evaluating the first three differences on one residue search gives 512 as the first positive such k. The corresponding ambient tests are impractically large here.
* I considered the strict growth of general intersections in [Blomenhofer–Casarotti, Lemma 3.2](https://arxiv.org/pdf/2312.12335). Strict growth alone allows a whole interval of partial increments. It does not settle the missing adjacent ranks. Applying the stationarity argument after fixing one of the frame types also introduces a fixed, generally non-invariant quotient. I did not obtain the irreducibility argument needed to rule out plateaus there.
* A differential version might lift a deficient specialization. If a matrix J(x) of tangent bases has a kernel K at a chosen point and cokernel L, a first variation v supplies a map K → L by restricting the derivative and projecting. A map of rank r would increase the known generic lower bound by r. To see this, put the original matrix in block form diag(I,0). Along the line of variation, the leading coefficient of a minor adjoining the corresponding r rows and columns is the determinant of that derivative minor. The difficult part was proving that a derivative map has enough rank when both the kernel and cokernel depend on the same frames. No differential assertion is needed in the final reduction.
* In an eight-coordinate cut of dimension n=m+8, a projected-rank-one plane with three vectors in the old space H leaves a trace of size m−3. A fixed number of these partial spaces only adjusts the leading slope in chunks of roughly a quarter of a tangent. Using many allows finer adjustment because 4(m−3)−(4m−15)=3. Intersections of partial spaces alone pose no immediate linear obstruction at small densities. For example, in three disjoint coordinate groups of size l choose triples (i,j,i+j modulo l). Two distinct triples share at most one coordinate, so no four-subset contains both, and the partial spaces are independent. This example makes no assertion about spanning together with full tangents.
* For the mixed trace seek counts a,c satisfying (4n−15)a+(n−3)c=binom(n,4) exactly. Set 4a+c=4P−z. A linear z in each residue modulo eight keeps a cubic and c quadratic. Solving the integrality constraints on the first four values gives the coefficients in the paper. The method supplies a second free parameter at the first cut. Repeating ordinary symmetric tag counts would lose this benefit. The successful schedule uses independent old tag counts, one square auxiliary problem at each of the next two levels, and small terminal steps.

## Checks that changed the search

1. A partial frame uses only the first three vectors. Choosing the same identity chart on four rows for every frame inadvertently confined all the three-planes to a fixed hyperplane. At n=8 the computed rank was only 49 of 70. Allowing all three vectors to vary on the fourth pivot row yielded rank 70. For n=8,9 the current discovery program uses this enlargement. Other charts are specializations certified by successful minors.
2. Some square one-block counts placed too many columns in the rows meeting the first block exactly once. At n=16 the candidate (14,14,14) in the order full, carrier, first tag has 14·32=448 tagged columns supported on just 8 binom(8,3)=448 such rows. The carriers produce further columns there, so these counts cannot be independent. The final counts at 16,17,27 are explicit exceptions to the general rounding algorithm. They are auxiliary choices, unrelated to secant defects.
3. After the arithmetic reduction the original choices for several three-block seeds in dimension 25 were deficient. Rows containing two indices from the first block and one each from the next two have dimension binom(8,2)·8²=1792. First-block tags and tagged carriers are zero there. For instance with q=0, u=24 and only 12 ordinary tags on the last two blocks, at most 24·21+12·32=888 columns can contribute. For a free carrier only its three old vectors varied into the first block can contribute there, each with at most seven independent variations modulo its projected line. Redistributing columns into full tags on the second and third blocks gave better seeds. The constants 1930 and 78 in the program are search heuristics. Their only role is to specify candidate counts. All counts, sums, determinant orders and residues must then pass independently.
4. A degree-four residual at three blocks has 512 more rows per new coordinate. Taking a fourth block of width two or four instead of eight reduces the cost of many determinant calculations. All partitions are certified by checking nonnegative entries, exact count sums, exact width sums and equality of the nominal column and row counts. No packing optimality is assumed.

## Reproducing the finite calculation

Use Python 3.9 or newer with assertions enabled and a C++17 compiler. Run from the repository root. The directory of mixed certificates must be present for replay. Neither execution of discovery nor access to a network is required for replay.

```sh
mkdir -p build
c++ -O3 -std=c++17 code/verify.cpp -o build/replay-int
python3 code/mixed.py
python3 code/mixed.py --jobs > build/mixed-jobs.txt
python3 code/mixed.py --verify build/replay-int > build/mixed-replay.log
python3 code/mixed.py --log build/mixed-replay.log
```

The historical transcript can be checked with `python3 code/mixed.py --log logs/verify-mixed.log`. Transcript checking assumes that the transcript is authentic. Fresh replay reconstructs every minor. On macOS an optimized build uses bounded single-precision matrix products. Details of the bound and the separate integer implementation are in [verification.md](verification.md).

```sh
c++ -O3 -std=c++17 -DTR31_ACCELERATE -framework Accelerate code/verify.cpp -o build/replay
python3 code/mixed.py --verify build/replay > build/mixed-replay.log
```

To repeat discovery use a new copy of the repository, as discovery writes its own certificate files. The search uses a deterministic integer stream, starting at seed 42 and advancing the seed on a failed rank test. The discovery matrix routine is shared with the ordinary search. The replay program is a separate implementation.

```sh
c++ -O3 -std=c++17 code/mixed.cpp -o build/mixed
python3 code/mixed.py --discover build/mixed > build/mixed-discovery.log
```

On macOS add `-DUSE_ACCELERATE -framework Accelerate` when compiling the discovery program for faster matrix products. The flag `--resume` skips existing discovery files. It should always be followed by a full replay.

### Format

Header `-5 4 n t h1 h2 h3 h4 m det` gives the degree, dimension, frame count, four block widths, minor order and nonzero determinant modulo 251. Width zero denotes an unused block. The t frame records have two integers tag and kind before their row-major frame entries. The final two lists give the m row indices and m raw column indices as in [verification.md](verification.md). Column slots below start at zero.

* A tag of zero allows any variation coordinate, subject to the kind. A positive tag means the frame is zero on that block and the variation coordinate must belong to that block.
* Kind 0 is full. Kind 1 allows only slot 3. Kind 2 requires a first block, a tag other than 1, zero first three slots on the first block, and a nonzero vector there in slot 3. Slots 0 to 2 may vary subject to the tag. Slot 3 may vary only for free frames and only on the first block.
* The file name encodes n, the number of cuts and triples of frame counts by tag in order of kind. Verification uses the groups in the actual file. The name is only an index.

### Independent arithmetic audit

The count functions in [mixed.py](../code/mixed.py) use integers and exact rational numbers. The main logical checks are as follows.

1. Check the integer-valued polynomials a and c on four values per residue, then their differences and the exact row-count identity. The starting tests use dimensions 8–15, 16–23, 17–24, 24–31 and 32. Their indices are actual vector dimensions.
2. Form B1, the square one-block auxiliary problem called B₀ in the paper, and C1, called C₂ there. The signed cases use the low and high ordinary counts. Subtract the square trace counts and attach the trace free counts as the new tag. These are Ctarget and Dtarget. Each sign is checked separately.
3. For n from 32 through 16447, inclusively, check all four D systems. The signed slack agrees with binom(n,4)−s(4n−15). For 64 through 16447 check the increment to n+16384. The periodic argument in the paper proves the same increment rule on all translates. The increment is componentwise the same except for the first tag, which changes by an extra amount of the correct sign.
4. Strengthen each finite D system by monotone changes of its first full tag and second carrier tag. Preserve the sign of slack. Remove whole eight-coordinate increments until at most 167 coordinates remain. Select a seed at dimension 24 or 25 of identical slack. Decompose the difference from this seed into steps. For each step of width w with old counts (a,b,c,d,e), check 32(a+b+d)+24(c+e)+w(4q+3u)=512w, where q,u are the fixed free counts of the D family. The code checks that the steps sum to the required width and every required count. The old tag groups are independent inputs to each test. The new tag is the previous trace's free group.
5. Check every distinct test from this process with the exterior-coordinate verifier. The extra 9–15 ordinary cases in the theorem are provided by the short quartic inventory. The degree-four cases at dimension eight are handled in the exceptional and ordinary small-format arguments.

## Possibility of higher exterior degrees

The same kind of partial trace exists at degree p. Its nominal size is l=n−p+1 and a full tangent has size d=pl−(p−1). Consequently p partials gain p−1 columns over one full frame. The equation da+lc=binom(n,p) has no elementary divisibility obstruction. For example a=binom(n,p) and c=−(l−1)binom(n,p−1) solve it, since p binom(n,p)=l binom(n,p−1). Moving along the integer solution set may make c small and nonnegative. The identity alone gives no positive interpolation statement. A working higher-degree argument still needs usable nonnegative mixed counts, a compatible schedule in subsequent residuals and exact proofs of the seed ranks. No classification for p≥5 follows from this proposal.

## Cubic interpolation and verification, 2026-12-29

For degree three, three partials give 3(n−2) columns and one full frame gives 3n−8. With m=9j+5, choosing y=j+1 partials makes the quotient (binom(m,3)−(m−2)y)/(3m−8) the integer 1+9 binom(j+1,2). This trace, its first difference at step nine and its second difference have the counts in [cubeanchor.tex](../cubeanchor.tex). A symmetric proposed final step of width two would add two full frames to each old tag and nine to the new tag. Searching for a minor in that particular system failed. Alternating between symmetric counts and unequal old tag counts permits two different steps, adding four frames entirely to the first or entirely to the second old tag. Both are certified. The rank of the discarded symmetric system is unnecessary.

An alternative m=9j+1 uses y=4j and 9 binom(j,2)+4j full frames. Each of the two old tagged groups in the previous second difference can trade a full triple for three pairs. Their cyclic orientations give exactly the previous derivative columns. This change of trace covers the same target dimensions as the first family with width reduced by five and index increased by one. It avoids some of the larger residual certificates found in exploratory searches with the first family alone. The search heuristics and a failure to find a preferred width or small determinant carry no implication about secant defectivity.

The nine initial determinants are stored in [certificates/anchor](../certificates/anchor/). The portable C++17 replay and Lean now give separate verification paths. The discovery coefficients, modular inverse certificates and Lean inputs can be regenerated in a copy of the project using the following commands.

```sh
mkdir -p build certificates/anchor
c++ -O3 -std=c++17 code/anchor.cpp -o build/anchor
build/anchor
c++ -O3 -std=c++17 code/verify.cpp -o build/anchor-check
build/anchor-check certificates/anchor/*.txt
python3 code/words.py --anchor
python3 code/anchor_link.py
lake build TR31.CubeAnchorOne TR31.CubeEndpoint TR31.CubeEndpointOne TR31.CubeAnchorTag
```

The first eight tests are linked to their geometric frame counts in CubeAnchorConcrete. The additional order-120 test is linked in CubeAnchorOne. The first trace statement is CubeAnchor.square_trace and the second is CubeAnchor.One.anchor. Both have no hypotheses on finite tests. The separate endpoint theorems are implications from the corresponding trace input and the one-cut tests for all the prescribed progressions. The trace assertions alone do not resolve all secant dimensions. See [word-check.md](word-check.md) for the independent checks of the residual determinants.

Transcripts are [anchor-discovery.log](../logs/anchor-discovery.log), [verify-anchor-integer.log](../logs/verify-anchor-integer.log) and [anchor-verification.log](../logs/anchor-verification.log). Replaying the C++17 discovery into a separate directory produced byte-for-byte identical anchor text files. The independent C++17 verifier recalculated all nine determinant residues in the specified order. The Lean determinant identities can use a different column order and do not assume those residues.

Run `lake env lean code/AnchorAudit.lean` to display the relevant definitions, theorem types and axiom dependencies. The final two examples check that the two verified trace theorems discharge the trace inputs to both endpoint implications. The transcript is [anchor-theorems.log](../logs/anchor-theorems.log). Separate regeneration of the nine packed Lean inputs followed by byte comparisons also passed.
