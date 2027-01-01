# [MF-31] Positive stability through order six and sharp sectors under a rank constraint

### Affected entry

[MF-31](https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/main/matrix-functions-and-stability/MF-31/README.md), the real strict two-power question in [Hershkowitz and Keller, Question 6.2, p. 122](https://u.math.biu.ac.il/~nkeller/P-matrices.pdf#page=18).

### Correction or result

Please retain **Partially resolved**. The accompanying manuscript *Positive stability of P²-matrices through order six* proves the original implication for all real matrices of order at most six. It preserves the count of nonpositive-real-part eigenvalues under a single principal deletion in every order. At order seven the implication holds under a cubic annihilating identity. A general proof or counterexample is still needed.

### Evidence

The two coefficient tests imply 3N < 2n for positive order n and N unstable eigenvalues counted with multiplicity. The individual principal minors give a median construction on a box forcing N to be divisible by four. The full ordinary square is taken before restriction. See manuscript Theorems 1.1 and 1.2 and the proofs in the attached source archive. In particular the four-dimensional Q² spectra in the original paper cannot be realized by real P²-matrices.

Run lake build, lake env lean Audit.lean and lake env lean Direct.lean. Principal names include MF31.stability_through_six, direct_through_six, MF31.count_delete and MF31.stable_seven_cubic. The archive includes pinned dependencies, build logs and an independent AI semantic review of the through-six proof. GPT-6 through OpenAI Codex generated the work. Human review and catalog verification are pending. No full-solution label is requested.

### Rating implications, if any

No change proposed.
