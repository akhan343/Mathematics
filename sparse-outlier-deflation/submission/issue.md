# [KE-01] Solution claimed in exact arithmetic with a quadratic outlier term

### Affected entry

[KE-01 — Exploit spectral outliers without losing input sparsity](https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/main/linear-systems-and-elimination/KE-01/README.md), the question for arbitrary nonsingular real matrices and bounded singular tails.

### Correction or result

I propose **Solution claimed** for review. The attached paper *Sparse outlier deflation in exact arithmetic*, Theorem 2.1, Corollary 2.2 and Sections 2.2–2.3, claims the full arithmetic target. The stronger version uses no multiplication premise. It obtains relative physical residual at most $\varepsilon$ with probability at least $0.99$ in worst-case

$$
O\left((N\kappa+k^2)[1+\log(n\kappa_2(A)/\varepsilon)]^{26}\right)
$$

operations. For integral $k\ge0$ this implies the proposed estimate for every fixed $\omega_0>2$. The input consists of the nonzero entries and indices, $b$, $k$, $\kappa$ and $\varepsilon$ as in the entry. No supplied spectral endpoints, gap, symmetry, coherence, tail flatness or sparse factorization are required.

The computation assumes unrestricted exact real registers with comparisons and direct entry access. It counts arithmetic on large integers or dyadics at unit cost. It uses comparisons and field operations to extract bounded signed coefficients. There is no bit complexity or fixed-precision claim. Please review that model interpretation in particular.

### Evidence

Sidney Holden's [September 2026 report](https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/main/references/holden-ke01-2026-09-12/report.tex) supplies the deterministic branch when $k\le\kappa$. In the remaining branch normalize the largest entry and try squared scales $s=n^2/4^j$. An exact nonzero Rayleigh witness is mandatory before reducing $s$, so the scale search is bounded even on bad draws. At a reached scale round the sparse input to $C=2^{-j-2}B$ and put $h=64\kappa^2s$. A signed Walsh sketch and a polynomial filter give $F=(CC^\top/(16h))^{10L}\Omega$, with $L=10+j+\lceil\log_2(n/\varepsilon)\rceil$. Set $Y=C^\top F$. Only the small matrix $h(I+F^\top F)+Y^\top Y$ is needed for a Woodbury correction.

A radix evaluation through the sparse and Walsh factors recovers two small integer moments. The tall block is never decoded. Rounded dense products then implement Newton–Schulz inversion. Storing each column along the output digit index reduces each subsequent dense action to one packed dot product and linear decoding. A uniform error bound for normalized operands controls the resulting nonlinear action through Chebyshev doubling. Fresh sign probes of the shifted inverse power supply the scale test. Every offered candidate is checked against the original residual.

The attached source bundle contains `lean/KE01/Main.lean`, `REPORT.md`, `docs/independent-audit.md`, the pinned Lake environment and verification logs. The main names are `KE01.quadratic_solver` and `KE01.KE_01`. `VerifyTarget.lean` reads the theorem back with Mathlib singular values and explicit sums of squares. Reproduce with `sh scripts/verify.sh` in the package root and optionally `lake env leanchecker --fresh --verbose KE01`. The 30 December 2026 local clean project build, transitive audit and kernel replay passed under Lean 4.37.0-rc1. The axiom audit covered 4,976 declarations in 128 modules and permitted only `propext`, `Classical.choice` and `Quot.sound`.

The formal result concerns explicit kernel charges composed over fair-coin trees. The correspondence to sparse elementary operations is also reviewed in writing. No verified compiler is claimed. GPT-6 through OpenAI Codex generated the work and separate AI agents reviewed it. No external human peer review or catalog rerun is asserted. Please keep the claim distinct from the repository's **Lean verified** status pending an immutable public source revision, correspondence review and independent rerun under the repository protocol.

### Rating implications, if any

No rating change proposed.
