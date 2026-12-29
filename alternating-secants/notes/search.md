# Literature and provenance log, 2026-12-29 (New York)

GitHub connector, ajt60gaibb/OpenProblemsInNLA on its default branch. 
Read [TR-31](https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/main/tensor-computations/TR-31/README.md)
(blob ead2f1b394b8437f68f175a03ed1d7deae9fbbf6),
[contribution instructions](https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/main/CONTRIBUTING.md)
and catalog front matter. Status partially resolved, checked there on 2026-09-10.
Issue and PR search for each of `"TR-31"`, `"alternating tensor"`, `"four-exception"`, `"Baur"`, `Grassmannian` within that repository,
plus commit search for `"TR-31"`. Inspected titles and matches.
PRs 326 and 341 for the ID search were unrelated, as were PR 459 and issue 499 for Grassmannian.
No TR-31 solution identified. Search results may omit comments, unindexed branches or other repositories.
[Clopen](https://clopen.solutions/OP-00139/) showed Open, review date 2026-10-06.

Web queries `"Grassmannians" "nondefectivity" defect secant 2026 conjecture alternating tensors 2026 resolution Baur Draisma`
and `"secant" Grassmannian planes 2026 non-defectivity conjecture alternating tensors site:arxiv.org`.
Read Oneto–Ventura §2.2.3, BC §4 and AOP §§1, 4 (arXiv v1).
AOP's printed inequality after restriction in Prop. 4.3 is reversed for an exact sequence starting with zero.
The bound needed is an upper bound for the dimension of the kernel, which is the correct direction of the exact-sequence argument. We use a block matrix directly.
AOP Remark 4.2 notes failure with three blocks of size 3 and uses 6. For our computation the external block sizes will be different.

Later checks on the same date concerned proofs and provenance. Read
[Arrondo and Bernardi](https://arxiv.org/abs/0903.2757) for the
Veronese inclusion and the difference from Chow rank.
[Torrance and Vannieuwenhoven](https://arxiv.org/abs/2005.12436)
§4 and (6.1), Table 3 give the earlier lattice construction and the
same 27-step count after a shift. [Doležálek and Ken](https://arxiv.org/abs/2503.21972)
Remark 3.13 discusses unequal steps. The point counts agree in
some settings even when the ranks do not. No deduction of a Grassmannian
secant dimension from a Chow dimension was used.
See [the flattening review](compression.md) for the subsequent searches
on linear rank methods, including GMOW and Buczyński.

2026-12-29, after developing the two-stage split. Checked
[Blomenhofer and Casarotti on joins and reducible secants](https://arxiv.org/abs/2509.10443),
in particular the stationarity argument and Theorem 3.3 for several
kinds of summands. This is relevant prior work for the prefix bound
in the large-format calculation. The specific two transfers and their
application to TR-31 are separate steps.
