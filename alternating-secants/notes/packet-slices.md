# Shorter terminal tests by splitting the carrier block

This is an exploratory alternative. No primary result depends on these tests. Use the direct signed and mixed transcripts for the proof.

At the terminal level in exterior degree p each allowed row has exactly one coordinate in each of p blocks. Let A denote the carrier block, originally of width 8 in degree four or 5 in degree five. Split A into disjoint slices of sizes 4+4 or 2+3 respectively.

Every full frame tagged by A vanishes on A, with replacements into A. Its replacements in one slice are zero on rows belonging to the other slice. It therefore gives p times the width of each slice in columns on that slice. The same frame parameters can be used across slices. For every frame with a different tag, choose one slice and specialize its A coordinates outside that slice to zero. All its permitted directions lie outside A. The resulting columns are supported entirely on the assigned slice. This works for both full frames and carriers. For a carrier the first p−1 slots already vanish on all of A.

For a slice of width k and final block of width w, with a full frames tagged by A, assign the remaining frames until their nominal total equals

    k ((original width)^(p−2) w − p a).

A frame with tag of width u contributes pu for a full frame and (p−1)u for a carrier. If both slice tests are square and attainable, simultaneous attainment follows by the nonvanishing of a product of two polynomials on the shared parameter space. The diagonal blocks give the full result. Old equal-width blocks after A and before the final block may be permuted. This allows many identical test keys to be reused.

[packet_slices.py](../code/packet_slices.py) uses bounded subset sums to find such allocations. Among equal weights reached by a prefix it keeps the least sum of squared discrepancies from proportional allocation, breaking ties by the lexicographic order of counts. The remaining choices depend only on the weight. An unavailable split falls back to the original width. The script reports the ratio of the sums of cubes of the proposed and original orders. This compares dense elimination costs only.

For a reproducible sample, from the root use the following commands after building the ordinary verifier.

```sh
python3 code/packet_slices.py --sample build/verify-int
python3 code/packet_slices.py --sample build/verify-int --quartic-two
```

On macOS an optional `--accelerate` flag uses the accelerated discovery path. The script builds temporary copies of the discovery programs with the shorter A width, leaving the primary source and certificates unchanged. It samples equally spaced original jobs, tries seeds 42 and 43 and replays successful minors using the specified independent executable. To retain the original verifier's width conventions it pads A with zero rows at the end of the slice. The lexicographic row indices of the selected minor are unchanged, since the slice consists of the first A coordinates. Replacement coordinates in all later blocks and all column strides are adjusted accordingly. A failed search only reports that a sample remains unresolved.

## Recorded experiment

The [exploratory log](../logs/packet-slices.log) records the two commands above using Accelerate for both programs. With widths 4+4 all 2,788 quartic tests admit an arithmetic split. With widths 2+3 all but 44 of the 6,686 quintic tests admit one. After identifying equal tests and permuting equal old blocks, the sums of cubes of the orders are 7.14% and 8.15% of the original totals, respectively. All 47 sampled quartic pieces and all 47 sampled quintic pieces had verified nonzero determinants. The more aggressive quartic strategy allowing slices of width two left several searches unresolved. These samples do not certify the unsampled smaller tests.
