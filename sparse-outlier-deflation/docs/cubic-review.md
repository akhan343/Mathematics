# Semantic review of the hybrid cubic solver

**Verdict.** [`TracePower.sparse_filtered`](../lean/KE01/CubicRate.lean) and its [coordinate-input wrapper `Coordinates.filtered`](../lean/KE01/CoordinateRate.lean) give one metered algorithm covering every admissible input in the exponent range $\omega\ge3$. I found no gap in the branch logic, conditional success estimates or pathwise inequalities for this ledger. Two qualifications are essential for [KE-01](https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/main/linear-systems-and-elimination/KE-01/README.md). The estimate leaves the general case $2<\omega<3$ unresolved. The interpretation of the metered tree as sparse elementary operations still uses an implementation argument outside Lean.

A separate Codex agent reviewed the integration on 29 December 2026. I contributed `Power`, `Switch`, `Refine*`, `LiveWork` and `PowerApply*`. This is internal AI review with that overlap. It complements the [mathematical review of the manuscript](filter-review.md) and the [earlier adaptive ledger audit](metered-audit.md). The latter's restrictions on $k$ and $\kappa$ concerned different theorems.

## Reading the statement

Write $Z=1+\log(n\kappa_2(A)/\varepsilon)$. With $C=\mathtt{cubicConstant}$, the theorem at $\omega=3$ simultaneously gives

* correctness of every vector returned on every path,
* unconditional mass at least $99/100$ of returning a vector satisfying $\|Ax-b\|_2\le\varepsilon\|b\|_2$, and
* total ledger charge at most $C Z^{300}(N\kappa+k^3)$ on every path.

`Coordinates` stores a set of column positions per row and the corresponding values. Its nonzero-value hypothesis and built-in uniqueness give `count`. Explicit sparse input can be grouped by row without changing the arithmetic on values. Repeated positions requiring summation would need a separate input-size convention. `Coordinates.solve` passes the denoted matrix to `hybrid`. `norm₂` is the square root of the sum of squares. `residual_sq` uses positivity of $\varepsilon$ and avoids the unrelated default norm on a function type. The determinant hypothesis is nonsingularity. `sv A k` uses zero-based descending singular values and the positive last singular value permits division. The quantifiers include $k=0$, $k=n-1$, arbitrarily loose $\kappa\ge1$, and even $b=0$. There is no gap, coherence, symmetry, factorization, estimated condition number or good-sketch hypothesis on the input.

`Metered.draw` has a finite normalized law, an outcome-dependent integer charge and a continuation. `Within` subtracts the charge before checking the continuation for **every** outcome, including mass zero. A leaf requires a nonnegative remainder. `erase` removes just the charges. `Safe` allows the explicit failure value `none`. The probability event requires `some x` and the residual inequality. Thus failure without a vector is included in the one percent allowance. One can replace `none` by the zero vector under an always-return convention without decreasing the success probability. No trial is retried until it passes.

The same code works for every $\omega\ge3$. The proof uses monotonicity of $k^\omega$ for $k\ge1$ and handles $k=0$ separately. There is no assumed multiplication primitive. Conversely, with $N=n=k^2$, $\kappa=1$ and a bounded condition number, $k^3$ can exceed $N\kappa+k^\omega$ by a polynomial factor for any fixed $2<\omega<3$. Such parameters are feasible even for diagonal inputs. This comparison of **bounds** gives no lower bound on algorithms.

## Branches and checks against the paper

1. **Holden's baseline.** If $k\le\kappa$, including equality, [`Baseline.solve`](../lean/KE01/Baseline.lean) applies CG to $A^\top A$ starting at zero, with initial pullback $A^\top b$. It applies $A$ and $A^\top$ successively, tests the physical residual before the next step, guards divisions, and stops after at most $n$ updates. The final unchecked iterate is exact by `n_residual` specialized to zero tolerance. [`BaselineProof`](../lean/KE01/BaselineProof.lean) transfers the ATLAS Krylov optimality theorem via $\|e\|_{A^\top A}^2=\|Ae\|_2^2$. The polynomial witness annihilates the first $k$ squared singular values. Its factors have modulus at most one on the smaller values, even with ties. The remaining Chebyshev interval is $[\sigma_n^2,(2\kappa)^2\sigma_n^2]$. The degree and singular data appear only in the proof. Initialization costs $2N$, one test $2N+5n+3$ and one update $4N+12n+4$. `holden_uniform` bounds the result by $64N\min(n,k+8800\kappa(1+\log(1/\varepsilon)))$. `pay` attaches the actual operation count to a deterministic one-outcome node.
2. **Scaling and schedule.** Otherwise $1\le\kappa<k<n$. [`hybrid`](../lean/KE01/Filtered.lean) reserves $64N$ and scales $A,b$ together by the reciprocal maximum absolute entry. `normalizer_spec` and `scaled_residual` justify using the same solution, support and singular ratios. Below, $A$ denotes the scaled matrix. At trial $j$ let $s=n^2/4^j$, $L=10+j+\mathtt{doublings}(n,\varepsilon)$ and $u=16\kappa^2s$. [`Early`](../lean/KE01/Early.lean) chooses the least power of four $R\ge4$ with $R\kappa\ge k$. Thus $k\le R\kappa\le4k$ and $R\le4n$. The base $B$ rounds $(2000000L)^2$ up to a power of four. Put $\rho_i=\min(B^{i^2},R)$, $v_i=u\rho_i$, $\gamma_i=\rho_{i+1}/\rho_i$, and let $T$ be the first index with $\rho_T=R$. The reached-trial invariant gives $\rho_i\sigma_{k+1}^2\le v_i$. This stronger form matters at the top, where it gives the $1/R$ saving.
3. **Initialization differs from [`filtered.tex`](../filtered.tex).** The manuscript's general construction uses an unmasked terminal descent at multiple shifts, with a batch multiplication argument. [`EarlyStep`](../lean/KE01/EarlyStep.lean) first builds the earlier masked chain with $\kappa'=\kappa\sqrt R$. Its *raw* inverse is at $16(\kappa')^2s=v_T$. One additional sample at equal shifts $v_T$ uses that inverse for probes. Its common column draw is made on the stack of the new and old sampled row blocks. `Edge.good` applies `interior_step` with both original matrices equal to $A$. The coverage parameter comes from the old chain. This is valid since the equality branch of that lemma holds. No claim that the new $R$ covers the masked endpoint is needed. `top` uses the original spectral bound and controls the old probing ratio by $B^3$. [`EarlyFilter`](../lean/KE01/EarlyFilter.lean) keeps the newly sampled layer, replaces its core inverse with one fresh filtered inverse, and descends $T$ unmasked edges. Once the sampled matrices and weights are stored, later inverse evaluations have no call to the old chain. In particular they pay no final iterations at $\kappa'$.
4. **Adaptive correctness.** `Safe` for an intermediate state asserts law normalization, selector floors and valid applications even on failed samples. `Good` adds a dominated subprobability measure with a mass lower bound, row and dual comparisons, resource checks and inverse accuracy on positive mass. The previous raw inverse and the column solver on the two-block stack are justified successively. The same columns serve both blocks. `descend_accurate` uses both transfers. The probability argument tracks unnormalized mass throughout. It needs neither independence of adjacent success events nor a new sample conditioned on surviving a later test.
5. **Outer decisions.** [`EarlyOuter`](../lean/KE01/EarlyOuter.lean) uses $1000L$ fresh sign vectors and $10L$ scaled inverse applications per vector. Advancement takes priority and requires a nonzero witness with $\|Ay\|^2\le4s\|y\|^2$ on a clear path. This proves `Reached` even if inverse accuracy failed. If the trial stops, a candidate is returned only after the physical residual check. On surviving histories, $s\le\sigma_n^2$ suffices for an accurate answer. In the other case the power test bounds the mass of missing all witnesses. `lost_le` accounts for the warm chain, five units for the extra edge, one for the filter, five per subsequent edge and one for output, at most $100L$ units of $1/(10^8L^6)$. `risk_bound` dominates this by $1/(100(j+1))-1/(100(j+2))$. The finite recursion telescopes to the claimed failure budget. The condition-number-dependent termination measure is proof infrastructure.

## The filtered kernel

For a sampled $m$ by $d$ core $C_*$ at shift $v=v_T$, [`PowerCore.frame`](../lean/KE01/PowerCoreFrame.lean) produces an analytical orthonormal frame of dimension $t\le\min(k,m)$, invariant under $C_*C_*^\top$, with complementary squared action at most $16v$. This frame is never supplied to the program. In particular the sketch can depend on the selected dimensions and rank budget without knowing $t$.

[`FastEmbed`](../lean/KE01/FastEmbed.lean) uses the **unnormalized** signed Walsh map, with padding to the least power of two $D\ge\max(1,m)$, and unweighted dyadic Bernoulli selection. The paper presents a normalized power-of-four variant. The formal width is $r=\min(D,10^{20}(k+1)L^8)$. Overflow gives the zero map, which is charged and included in the failure analysis. The sign moment bound controls all transformed entries of the fixed frame. The trace estimate applies to the frame divided by $\sqrt D$ in the proof. Since the common retention rate satisfies $pD\ge1$, removing the normalization still gives a squared lower bound $1/2$ on the frame on the good event. The deterministic squared norm bound is $D\le2^L$. [`PowerApplyBoost`](../lean/KE01/PowerApplyBoost.lean) applies these facts conditionally on the preceding core. `Pad.recover` makes the fixed sample space compatible with each active width, including zero rows.

Let $\Omega^\top$ be the sketch, $F=(C_*C_*^\top/(16v))^{10L}\Omega$ and $J=C_*^\top F$. The comparison proved by [`PowerCore.terminal`](../lean/KE01/PowerCore.lean) is
$$
 P=vI+J(I+F^\top F)^{-1}J^\top,\qquad
 P\preceq C_*^\top C_*+vI\preceq113P .
$$
The manuscript's sharper constant $33$ is unnecessary here. The formal comparison fits the factor $128$ in `improve`. [`PowerApply`](../lean/KE01/PowerApply.lean) constructs $K=v(I+F^\top F)+J^\top J$ column by column. It reuses $Fx$ and evaluates $vx+F^\top(vFx+C_*C_*^\top Fx)$ once per basis vector. This fuses the two moments in the manuscript. It does not require a dense tall product. $K$ is positive definite on every draw, including a rank-deficient or zero sketch. The stored inverse implements
$$
 P^{-1}x=v^{-1}(x-JK^{-1}J^\top x).
$$

Writing $M=\operatorname{nnz}(C_*)$ and $V=10L(4M+m+2)+(L+1)D$, the field-slot bounds can be read directly from the evaluation kernels.

| Computation | Slots |
| --- | --- |
| $F$ or $F^\top$ on one vector | $V$ |
| Construct $K$ by basis calls | $r(2V+4M+2m+2r)$ |
| `Cubic.invert` on $K$ | $4r^3+r(4r^2+2r+2)$ |
| Apply stored Woodbury map | $2V+4M+2r^2+2d+1$ |

[`PowerApplyRefine`](../lean/KE01/PowerApplyRefine.lean) uses degree $51200L$, endpoints $1/256,256$, and rolling Chebyshev evaluation. Its denominators depend on these endpoints and degree alone. `boosted_work` bounds the refined per-call charge by $10^{70}L^{26}(1+m+d+M+k^2)$ and setup by $k$ times that expression on **every** draw. `boosted_success` gives error $2^{-200L}$ on the dominated law. The success claim controls a map simultaneously on all vectors, so later applications do not require new embedding trials.

## Checking the resource bound

* [`Charges`](../lean/KE01/Charges.lean) computes `downCharge` for the warm start, including both probe batches even on the first rejected size check. A dense construction there is guarded by its own row and column caps. [`EarlyCharge`](../lean/KE01/EarlyCharge.lean) uses `Plan` with multiplier **one** for this chain. That parameter scales the charge for raw calls. Spectral correctness still comes from `context` at $\kappa'$. This distinction is necessary because a full solve at the enlarged ratio could exceed the desired budget.
* The new edge pays setup and both probes whenever its predecessor was clear. `edgeWork` checks both rectangular supports and dimensions before they can be used downstream. On a failed top check no filter setup is charged. On a clear top check `first.ops` charges construction and `bitCost`. On every clear final history `charge` charges all tests **and** the attempted solution, even on continuation. [`EarlyCost`](../lean/KE01/EarlyCost.lean) uses the actual compact dimensions and bounds each earlier clear prefix before charging the next draw.
* The top cap is $10^{30}L^{10}B^6(N/R+k^2)$. [`EarlyBound`](../lean/KE01/EarlyBound.lean) starts the application quota at $Q_0=4\cdot10^{70}L^{26}(\mathrm{topCap}+k^2)$. For $i=T-r-1$, it takes $Q_{r+1}=B\sqrt{\gamma_i}(\mathrm{cap}_i+Q_r)$. The unrolled estimate uses $\sqrt R B^{5T+7}\le RB^{26}$. The inequalities $k\le R\kappa$ and $R\kappa(N/R+k^2)\le N\kappa+4k^3$ pay for $kQ_0$ once and $\kappa Q_r$ for repeated work, separately. Each is bounded by $10^{2000}L^{200}(N\kappa+k^3)$. `raw_work` includes the additional outer sparse switch and refinement. `last_cost` pays $O(L\kappa)$ times the raw and sparse costs, using $\sqrt{1+16\kappa^2}\le5\kappa$.
* At most $6L$ phases fit in each trial. Every reached trial satisfies $L\le X=13Z$, and at most $\lceil X\rceil$ trials can occur. For the warm bound $\eta=1/3$, $\delta=3/10$, `Schedule.degree` is $33$ and `logPower` is $89$. `hybrid_budget` combines the phase and trial envelope and the additional $X^{200}$ allowance, giving $89+11+200=300$. In particular $C=(64+4\,\mathtt{ceilingCoefficient}(1/3)(10^{2000}+1)+10^6)13^{300}$ is absolute and positive. This is an asymptotic estimate with extremely large constants.

## Implementation boundary

`Work` annotates a value with a charge. `Code.Valid` proves the denoted linear action and an upper bound on that annotation. `Metered` permits general finite laws and cost functions. The kernel checks arithmetic identities and inequalities for the specified annotations. It has no generic interpreter proving that evaluating any such expression consumes its annotated number of elementary instructions. The following conventions are essential.

* Store the coordinate lists, their transposes and the compressed blocks. Compute the maximum over stored values and mask statistics by sparse passes and sorting. Interpret `mat` and `encode` as denotations. Re-enumerating all matrix indices or rebuilding filtered columns for each entry would invalidate the implementation argument. Evaluate each probe once across all coordinates, each column once, and each checked output once. Reuse the small inverse.
* Draw fair bits lazily. The full finite law includes unused suffixes after rejection. Integrating out a normalized conditional suffix leaves the observed prefix law unchanged. The client below checks the conditional filtered draw against its active fair tape and its skipped branch. `bitCost` covers the tape and its rate loop. A charge-preserving fair-bit interpreter for the entire adaptive experiment is outside this proof. In particular the $1000Ln$ output signs are absent as a separate line in `checkedOutput.ops`. The $1000L^2N$ setup allowance can cover those signs and median comparisons as detailed in the [ledger audit](metered-audit.md).
* The controller can find integer thresholds by comparison and repeated multiplication. `Refine.rounds_le` characterizes the degree search. On the filtered branch $\kappa<k<n$ and $\kappa'\le2\sqrt{k\kappa}$, so even a loose input bound causes no large control loop. The shift roots are products of supplied values and dyadic powers. The client verifies this explicitly for the new cutoff. Proof-only eigenframes, spectral data, survival events and transcendental inequalities need no oracle in the implementation. Each small inverse used numerically has a separate construction.
* The setup allowances include sparse assembly, sign generation, rate loops and scalar control. Sorting, index movement, caching and the conversion from coordinate storage to the sparse evaluation plan are justified by conventional algorithms. There is no machine-level proof of these steps or a floating-point or bit-complexity guarantee. [Small exact and binary64 checks](../filtered_checks/README.md) illustrate the distinction.

I found no necessary dense product of the original input or hidden repeated construction in this implementation. Describing the result as a fully verified sparse machine program or as a resolution for arbitrary admitted multiplication exponents would exceed the evidence.

## Replay of independent checks

Run from the project root after dependency setup. I tested this client with Lean 4.37.0-rc1. All nine printed declarations used only `propext`, `Classical.choice` and `Quot.sound`. The additional client results check the logarithmic exponent, the charge and law of the filtered draw, the residual in ordinary Euclidean length, the shift root and nonvacuity. The $4\times4$ matrix exchanges the first two rows of $\operatorname{diag}(4,3,3/2,1)$. It is nonsymmetric and realizes equality at $(k,\kappa)=(0,4)$ and $(2,3/2)$, exercising the hypotheses of both branches. The latter tail is nonconstant. This is a semantic check of the inputs, without enumerating the trial tree.

```sh
lake build KE01.CoordinateRate
lake env lean --stdin <<'LEAN'
import KE01.CoordinateRate
import Mathlib.LinearAlgebra.Matrix.Permutation
noncomputable section
open Matrix Finset KE01 KE01.Power KE01.TracePower
open scoped Classical
namespace CubicReview
#print axioms KE01.Coordinates.filtered
#print axioms KE01.TracePower.sparse_filtered
theorem exponent_check : cubicExponent = 300 := by
  have hd : ChainCost.delta (1/3) = 3/10 := by norm_num [ChainCost.delta]
  have hc : ⌈(197:ℝ)/6⌉₊ = 33 := by
    apply le_antisymm
    · rw [Nat.ceil_le]; norm_num
    · by_contra! h
      have : ⌈(197:ℝ)/6⌉₊ ≤ 32 := Nat.le_of_lt_succ h
      rw [Nat.ceil_le] at this
      norm_num at this
  norm_num [cubicExponent,Schedule.logPower,Schedule.degree,hd,hc]
theorem bits (m k L : ℕ) :
    PowerApply.bitCount m k L + (FastEmbed.setup m k L).ops ≤ Early.Params.bitCost L m :=
  Nat.add_le_add (PowerApply.draw_bits _ _ _) (FastEmbed.setup_spec _ _ _).1
theorem skip {n} (p : Early.Params n) (w : p.first.Ω) (hw : ¬p.before.clear w.1) :
    p.first.ops w = p.before.ops w.1 := by
  simp [Early.Params.first,Early.Params.filtered,hw]
def euclidean {n} (x : Vec n) := Real.sqrt (∑ i, (x i)^2)
variable {n k : ℕ} {A : Mat n} {κ ε : ℝ}
theorem readback (b : Vec n) (hkn : k < n) (hA : IsUnit A.det)
    (hκ : 1 ≤ κ) (htail : sv A k ≤ κ*sv A (n-1)) (he : 0 < ε) (he' : ε < 1/2) :
    let r := hybrid b hkn hA hκ htail he he'
    let P := fun x => euclidean (A *ᵥ x - b) ≤ ε * euclidean b
    r.erase.Safe P ∧ 99/100 ≤ r.erase.mass (fun z => ∃ x, z = some x ∧ P x) ∧
      r.Within (cubicConstant * (Schedule.logScale A ε)^300 *
        ((nnz A:ℝ)*κ + (k:ℝ)^3)) := by
  have h := sparse_filtered b hkn hA hκ htail he he' (le_refl (3:ℝ))
  have hp : (fun x => len2 (A *ᵥ x - b) ≤ ε^2 * len2 b) =
      (fun x => euclidean (A *ᵥ x - b) ≤ ε * euclidean b) := by
    funext x
    apply propext
    unfold euclidean
    rw [←len2_sum, ←len2_sum, Real.sqrt_le_iff]
    rw [mul_pow, Real.sq_sqrt (len2_nonneg b)]
    simp [mul_nonneg he.le (Real.sqrt_nonneg _)]
  rw [hp,exponent_check,Real.rpow_ofNat] at h
  exact h
#print axioms exponent_check
#print axioms bits
#print axioms skip
#print axioms readback

def flip : Equiv.Perm (Fin 4) := Equiv.swap 0 1
def W : Mat 4 := flip.permMatrix ℝ
def f : Vec 4 := ![4,3,3/2,1]
def test : Mat 4 := W * diagonal f
theorem ff (i : Fin 4) : 0 < f i := by
  fin_cases i <;> norm_num [f]
theorem testLive : IsUnit test.det ∧ test ≠ testᵀ ∧
    sv test 0 = 4 * sv test (4-1) ∧ sv test 2 = 3/2 * sv test (4-1) ∧ sv test (4-1) < sv test 2 := by
  have hu : W ∈ unitaryGroup (Fin 4) ℝ := by
    unfold W
    constructor <;> rw [star_eq_conjTranspose, conjTranspose_permMatrix, ← permMatrix_mul] <;> simp
  have hf : Antitone f := by
    intro i j h
    fin_cases i <;> fin_cases j <;> norm_num [f] at *
  have hs (i : Fin 4) : sv test i = f i := by
    apply singularValues_toEuclideanLin_of_unitary_mul_diagonal_mul_unitary
      _ f (fun i => (ff i).le) hf ⟨W,hu⟩ 1 _ i
    simp [test]
  refine ⟨?_,?_,?_⟩
  · rw [test, det_mul,det_diagonal]
    apply IsUnit.mul
    · exact isUnit_det_of_left_inverse (ortho_t (⟨W,hu⟩ : unitaryGroup (Fin 4) ℝ))
    · rw [isUnit_iff_ne_zero]
      exact (prod_pos fun i _ => ff i).ne'
  · intro e
    have h := congrArg (fun M => M 0 1) e
    norm_num [test,W,flip,f] at h
  · rw [hs ⟨0,by decide⟩,hs ⟨2,by decide⟩,hs ⟨4-1,by decide⟩]
    norm_num [f]
#print axioms testLive

theorem earlyRoot {n} (p : Early.Params n) (i : ℕ) :
    let e := min (Nat.clog 4 ((2000000*p.L)^2) * i^2) (Early.exponent p.k p.κ)
    Real.sqrt (p.v i) = 4*p.κ*(n:ℝ)/2^p.l * 2^e := by
  intro e
  have hr : p.ρ i = (4:ℝ)^e := by
    have hn : Schedule.rhoN p.B p.R i = 4^e := by
      unfold Schedule.rhoN Early.Params.B Schedule.base Early.Params.R Early.cut
      rw [← pow_mul]
      unfold e
      rcases le_total (Nat.clog 4 ((2000000*p.L)^2) * i^2) (Early.exponent p.k p.κ) with hl|hl
      · rw [min_eq_left hl, min_eq_left (Nat.pow_le_pow_right (by decide) hl)]
      · rw [min_eq_right hl, min_eq_right (Nat.pow_le_pow_right (by decide) hl)]
    unfold Early.Params.ρ
    rw [hn,Nat.cast_pow,Nat.cast_ofNat]
  have h2 (j : ℕ) : ((2:ℝ)^j)^2 = 4^j := by
    rw [← pow_mul, Nat.mul_comm,pow_mul]
    norm_num
  have hv : p.v i = (4*p.κ*(n:ℝ)/2^p.l * 2^e)^2 := by
    rw [Early.Params.v,hr,Early.Params.u,Recursive.baseShift,scale,mul_pow,div_pow,h2,h2]
    ring
  have hk : 0 < p.κ := zero_lt_one.trans_le p.d.bound
  rw [hv,Real.sqrt_sq (by positivity)]
#print axioms earlyRoot

theorem conditionalTape {n} (p : Early.Params n) (w : p.before.Ω)
    (F : FastEmbed.Ω n → ℝ) (fallback : ℝ) :
    let m := Early.Params.width p.before w
    (p.coins p.before w).avg (fun y => if p.before.clear w then F y else fallback) =
      if p.before.clear w then
        ∑ z : PowerApply.Tape m p.k p.L, PowerApply.tapeMass z * F (Early.Pad.pad n (PowerApply.draw z))
      else fallback := by
  intro m
  by_cases h : p.before.clear w
  · simp only [h,ite_true]
    rw [PowerApply.draw_avg p.k p.L (fun z : FastEmbed.Ω m => F (Early.Pad.pad n z))]
    simp only [Early.Params.coins,Early.Pad.pushed,Stack.History.avg,Finset.sum_mul,ite_mul,zero_mul]
    rw [sum_comm]
    simp [m]
  · have hu : totalMass (p.coins p.before w) = 1 :=
      (Early.Pad.total _ _).trans (FastEmbed.total _ _ _)
    simp only [h,ite_false,Stack.History.avg,←Finset.sum_mul]
    simp only [totalMass,Stack.History.avg,mul_one] at hu
    rw [hu, one_mul]
#print axioms conditionalTape
end CubicReview
LEAN
```
