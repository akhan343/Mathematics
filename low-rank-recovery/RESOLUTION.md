# [RA-17] Effective arithmetic classification and two families with strict savings

Draft for the [correction or resolution issue template](https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/main/.github/ISSUE_TEMPLATE/correction_or_resolution.md). Prepared 2026-12-29. This text has not been submitted. Before posting, use immutable public URLs for the paper, source, review and logs. All local links below refer to files in this archive.

### Affected entry

[RA-17](https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/main/randomized-and-low-rank-approximation/RA-17/README.md), particularly the remaining target and the September comparison. Retain the permanent identifier and the existing partial-result history. Also see [issue 196](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/196).

### Correction or result

Proposed initial status **Solution claimed**, pending review of the arithmetic answer and evidence under the [catalog procedure](https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/main/CONTRIBUTING.md#lean-verification).

The accompanying manuscript *A finite arithmetic formula for uniform real low-rank matrix recovery*, Theorem 1.1, supplies an effective answer for every integer $d\ge2$, $1\le r\le\lfloor d/2\rfloor$. It uses unrestricted real $d$ by $d$ matrices and real trace measurements, with one list distinguishing all pairs of rank at most $r$. It gives integer probes at the optimum and a universal collision theorem for every shorter real list.

One finite graph per pair has explicit size independent of the answer. Both vertex classes consist of integer matrices. A bound on integer projection heights and simultaneous rounding make its cover number exact. For every subset $T$ of the target vertices, let $a(T)$ count the measurement vertices avoiding all of $T$. If $w$ is one more than the number of measurement vertices, compute

$$
 Z=\sum_T(-1)^{|T|}(1+2^w)^{a(T)} .
$$

The answer is $\lfloor\nu_2(Z)/w\rfloor$. The recurrence and edge predicate in §1 use only finite arithmetic, with no real feasibility subroutine. There is no residual parameter exception in this formula. Its size is prohibitive. A succinct parameter rule giving practical numerical values in all cases would be a stronger result.

Theorems 8.1, 9.1 and 10.1 give upper bounds independently of evaluating this integer. These include $4d-5$ at rank one when $d-1$ is not a power of two, and $d^2-10$ at corank three when $d\ge7$ and $d\equiv\pm1\pmod8$. The latter gives $M(7,3)\ge10$, an instance raised in [Yang and Wang, §8](https://hexagonmath.org/pdf/2612.01101v1). The shorter arguments here still give intervals in size seven.

### Evidence

[PDF](recovery.pdf), [source](recovery.tex), [theorem comparison](REPORT.md), [printed statements](logs/statements.log), [local AI referee report](research/referee.md), [dated literature and priority record](research/literature.md). No external peer review or catalog acceptance is asserted. This is a proposed report accompanying locally checked files. It lacks an immutable public proof revision and catalog-side review.

The principal declarations are `RA17.trace_classification`, `RA17.Graph.two_adic_formula`, `RA17.Graph.answer_eq_mu`, `RA17.iff_enough` and `RA17.strict_gain`. The first quantifies over every pair of natural numbers without further hypotheses. Its optimality statement expands each trace and bounds both input ranks separately. The comparison with $4dr-4r^2$ uses $2r\le d$. The remaining arithmetic identities are proved internally. The main proof has no topological or solver assumption.

The source uses Lean 4.37.0-rc1, Mathlib `31ce06eaadf4a200c0e1407c5f10953cf606b8f8` and Tau Ceti `e0e414ce57522ba17560057ad0d7f2edab91bf0c`. See the [manifest](lake-manifest.json). Run `lake build`, `./code/audit.sh` and `./code/clean.sh` from the source directory. Local reruns used the pinned external cache. [Clean log](logs/clean-build.log), [axiom report](logs/audit.log), [full dependency traversal](logs/walk.log), [Nanoda main replay](logs/nanoda-main.log). Only `propext`, `Classical.choice` and `Quot.sound` occur. No catalog rerun, formal challenge acceptance or independent human review is implied.

A historical update is warranted separately. [Holden, continuation §5](https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/main/references/holden-ra17-continuation-2026-09-13/writeup/main.tex) and [Yang–Wang, Theorem 5.1](https://hexagonmath.org/pdf/2612.01101v1) together give 19 and 35 at $(6,1),(10,1)$. [Abdul-Hadi](https://github.com/nazeeh111/open-mathematics/blob/bc3d93b0dacf2fa79e81b421196528bcef7e21e7/problems/38-rank-one-recovery/verification.tex) supplies an earlier explicit size-six system. The unsigned index manuscript preserved in the [archived prior ZIP](https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/957c36750778d0414bdaab6ee0b92d6db7396253/references/holden-ra17-continuation-2026-09-13/prior/RA17_extended_partial_resolution.zip) already gives 139 and 247 at $(12,5),(16,7)$. These are conventional results. The [annotated comparison](research/bounds.md) distinguishes their sources from the new upper bounds.

### Rating implications, if any

No proposed change to the impact or difficulty rating. Please review the effective classification against the original target and retain the distinction between the formal general answer and the additional conventional numerical comparisons.
