# Semantic audit of the metered adaptive solver

**Verdict.** The two theorems in [Metered.lean](../lean/KE01/Metered.lean) jointly address the residual, success probability and worst-case charge for the same randomized algorithm. They establish partial results for [KE-01](https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/main/linear-systems-and-elimination/KE-01/README.md). The charge is a specified mathematical account of field operations with additional setup allowances. The proof does not derive the charge from a low-level sparse computation model. The paper gives an implementation argument for the remaining steps.

This review covers the adaptive cost additions after the [earlier probability audit](randomized-audit.md). A separate Codex agent reviewed `Charges`, `Phase`, `Envelope` and `Metered` on 29 December 2026. I contributed the auxiliary `Power`, `Switch`, `Refine*` and `LiveWork` modules. This is an internal AI review of the integration, with that overlap in authorship.

## What the statements quantify over

Both statements take an arbitrary real square matrix with invertible determinant, $1\le k<n$, $\kappa\ge1$, $\sigma_{k+1}\le\kappa\sigma_n$, $0<\varepsilon<1/2$ and a fixed $\eta>0$. The right-hand side can even be zero. The zero-based index `sv A k` is the $(k+1)$st singular value. No singular vector, factorization, gap, coherence bound or successful sample is supplied. The algorithm has no argument for $\eta$ or an input-dependent cost bound.

Put $N=\operatorname{nnz}(A)$, $Z=1+\log(n\kappa_2(A)/\varepsilon)$ and $\delta=9\eta/(8+6\eta)$. Define $q=34+2\max(26,\lceil12+25/(4\delta)\rceil)$ and $C_\eta=2\cdot13^q\,\mathtt{ceilingCoefficient}(\eta)$. Expanding [ScheduleBound](../lean/KE01/ScheduleBound.lean) and [Envelope](../lean/KE01/Envelope.lean) gives these precise upper bounds.

| Theorem in `KE01.TracePower` | Additional condition | Maximum charge |
| --- | --- | --- |
| `sparse_uniform` | None | $C_\eta Z^q(\kappa(N+k^{7/3+\eta})+k^3)$ |
| `sparse_cubic` | $\kappa\le k^{2/3-\eta}$ | $C_\eta Z^q(N\kappa+2k^3)$ |

The second copy of $k^3$ in the second row comes from `globalWork` adding the dense construction to its argument $Y=N\kappa+k^3$. Uniformity requires fixing $\eta$ independently of the input. Taking $\eta$ to zero with $k$ would invalidate the fixed logarithmic exponent.

Both theorems establish that every returned vector satisfies the physical squared residual test and that the mass of returning such a vector is at least $99/100$. Failure is an explicit `none` outcome. The matrix and right-hand side are rescaled together by the reciprocal of the maximum absolute entry. `normalizer_spec` and `scaled_residual` transfer support size, the singular ratio and the residual back to the original input. The client below also checks a version with a finite set of stored nonzero coordinates per row and the stored entry count. The real arithmetic is exact. Neither numerical stability nor a bit-complexity bound is proved.

The $k=0$ case is outside these theorems. The [paper](../chain.tex) invokes fast multiplication for its general dense exponent. Here the terminal construction is cubic, even in `sparse_metered` when `Fits` is instantiated with a smaller exponent. The paper's sharper dimension-sensitive estimate, the density extension and the positive definite extension do not follow from these two declarations.

For example, take integers $m\ge2$, $k=m^6$, $n=N=m^{13}$ and $\kappa=m^5$. A diagonal input with entries $2\kappa$ for the first $k$ positions, $\kappa$ up to the penultimate position and $1$ last satisfies the promise. For exponent three the target before logarithms is $2m^{18}$. The uniform bound includes $m^{19+6\eta}$, and the cubic theorem's extra hypothesis fails. This illustrates a gap in the guarantee. Diagonal systems themselves are easy and the example gives no lower bound.

## Coupling the cost to the random path

[Randomized](../lean/KE01/Randomized.lean) defines the finite probability tree. `Input.erase_measured` proves that erasing the charge labels from `Input.measured` gives that same tree. `Metered.Within` subtracts the label of the realized outcome at a draw, quantifies over every outcome including zero-mass outcomes, and requires the remaining budget to be nonnegative at a leaf. It is a worst-case bound. The well-founded recursion uses the condition ratio in its proof of termination. The operational continuation predicate uses the cap checks and the observed nonzero Rayleigh certificate.

[Charges](../lean/KE01/Charges.lean) attaches charges to the actual `Bank` histories in [Execution](../lean/KE01/Execution.lean). I checked the positions of the gates because rejected paths can otherwise conceal large costs.

* The initial terminal phase always pays setup and both probe groups. `coreCharge` consults the fresh row and column caps **before** charging a dense inverse. When both caps pass, `core_match` identifies the constructed value with the stored terminal map.
* Each later phase pays its predecessors' costs and pays the next charge only if the preceding history is clear. The first rejecting interior phase still pays setup and probes. Future phases and the output pay zero. Only `Bank.clear` is needed for this control flow. `Stage.pass` contains spectral information used solely in the probability proof.
* A clear completed history pays for all $1000L$ power starts and an attempted answer, even if continuation takes priority. `Input.advance`, `Input.accept` and the charge refer to the same `check` value. An implementation should evaluate it once and share the result.
* `Valid.padded_caps` and `Valid.padded_edges` in [LiveWork](../lean/KE01/LiveWork.lean) extend an intermediate segment by numerical zeros below its current index. The missing steps have zero left side and nonnegative right side. The terminal test remains unchanged. This allows `Valid.raw_work` to bound the **actual** preceding inverse used for a fresh draw, including a draw that later fails. No completed successful ladder is assumed.

[Phase](../lean/KE01/Phase.lean) handles this induction at both kinds of level. With $B$ the rounded schedule base, write $H=(\mathtt{coefficient}(2000000,\delta)+1)L^{q-11}Y$. The per-phase reserve is
$$
10^{13}L^3 B^3 H +15(10^{30}L^{10}k)^3.
$$
The count $J+1+T+1\le3L$ includes every terminal shift, the interior phases and output. Since $B\le4(2000000L)^2$, `phase_ceiling` absorbs the first term with nine powers of $L$ per phase and a further power for phase count. The cubic contribution needs at most 31 powers including phase count. `budget_log` gives $L\le13 Z$ on every reached trial. `Input.all_paths` charges at most $\lceil13Z\rceil$ trials. No conditioning on sketch success enters this arithmetic bound.

## Field operations and implementation boundaries

| Component | Checked correspondence and limitation |
| --- | --- |
| Sparse products | `Coordinates.apply` charges one multiply and one accumulation per stored entry. `mv` uses the canonical support specification. Shifted Gram applications cost $4\operatorname{nnz}(J)+2r$ for $r$ columns. A Woodbury switch with $m$ output coordinates adds $4\operatorname{nnz}(J)+2m+1$ to its inverse call. Recursive compressed applications pay compressed dimensions. |
| Polynomial evaluation | `Refine.roll` uses two callbacks, six vector operations and eleven scalar slots per step. It rolls two vectors and scalar denominators. Initialization and the final reciprocal and scaling fit `kernel_cost`. `divisors` establishes positivity independently of callback accuracy. The matrix in `Code.mat` is a denotation. Use `Code.eval` for applications. |
| Adaptive probes | [ProbeCost](../lean/KE01/ProbeCost.lean) identifies `columnCode` with `columnOp`, proves the response and rate identities, and bounds both batches. The column stack retains zero rows, with $n$ rows at a terminal step and $2n$ in the interior. Its nonzero count is at most $2N$. The implementation charges both products, the shift augmentation, the inverse evaluation, squaring, accumulation and averaging. The median is specified by `Classical.choose`. Odd block count makes its value unique, including ties. |
| Dense setup | For an $m$ by $r$ core, [ScheduleSetup](../lean/KE01/ScheduleSetup.lean) charges $2mr^2+r$ to construct its shifted Gram $G$. [Invert](../lean/KE01/Invert.lean) then forms $G^\top G$, inserts its columns into the identity with verified nonzero pivots, and multiplies by $G^\top$. This costs $4r^3+r(4r^2+2r+2)$ further slots. The input-sized normal matrix is never needed for this step. An application of the stored inverse costs $2r^2$. Empty cores are permitted. |
| Power test and output | [ScheduleKernels](../lean/KE01/ScheduleKernels.lean) charges $10L$ scaled applications per sign vector plus $2N+4n+2$ for the Rayleigh comparison. The computed length also detects zero. The answer includes $A^\top b$, and checking the candidate adds $2N+5n+2$. The check uses the original physical residual after common normalization. |

The significant remaining issue is **realization of the ledger**. `Work` pairs a value with a natural number. `Metered.draw` accepts an arbitrary finite law, cost and continuation. Lean verifies the particular formulas and their bounds. It does not automatically count operations used to compute a value, sample a law or implement a test. The following implementation arguments remain relevant when citing the theorems.

1. **Setup and sparse access.** `Trial.setup` reserves
   $$
   256(100L+1)5n+2n(10L)+2n(6+15L)+3N+1000L^2N.
   $$
   The first terms cover the two probe sign lengths, the bounded selector words and rate loops. Reweight a new row block once and its two column restrictions once each, keeping the old row block available. The $3N$ allowance is consistent with this sharing. `setup_bound` proves an upper bound on this expression. It does not verify a sorting, assembly or normalization program against the reserve. `prepare` itself precedes the metered tree. Start with stored coordinates, find the maximum on that support, maintain row and column orders, and scan marked entries for the endpoint. Sort the light-row energies in groups, discarding the entire group straddling the cutoff. These operations need $O(N\log n)$ including index work. A literal dense evaluation of `encode`, `normalizer`, `packedCore` or the predicates defining the mask could cost much more.
2. **Random draws and control.** [SelectorBits](../lean/KE01/SelectorBits.lean) proves each conditional selector law as a pushforward of fair words and gives the dyadic weights. The tree still uses a full finite draw with unused outcomes. A sequential implementation draws fresh signs and words only up to the first cap violation. The full law has normalized conditional tails, so integrating out the unused tail preserves the observed prefix. An explicit fair-bit interpreter with early exit and a charge-preservation proof is absent. Power-test signs have no separate term in `checkedOutput.ops`. There is space in the reserve for those signs and median comparisons. For $L\ge10$, $100L+1\le2^L$. Merge sorting the block values needs at most $L$ passes, hence at most $2n(100L+1)L$ comparisons for both batches. These and $1000Ln$ power signs together use at most $400L^2N$. The client checks this arithmetic. Index manipulation and the sorting algorithm itself are outside that check.
3. **Scalar controls.** The log ceilings in `Cubic.doublings` and `Refine.rounds` can be found by doubling and comparison. The square roots of shifts and weights are products of known input scalars and dyadic powers. No general algebraic root oracle is needed. The paper switches to CGLS for $\kappa\ge n$. The metered solver continues to use the chain for these supplied bounds. Thus one cannot bound the final degree search by $O(L)$ solely from the formal hypotheses. Precompute this search once per trial in $O(1+\log\kappa)$ steps, absorbed by $O(N\kappa)$ even if the supplied bound is loose. This control cost is separate from the rolling kernel's explicit slots.

I found no uncharged dense operation required by the mathematical construction under these conventions. A stronger claim that Lean proves the complete operation count of a sparse machine program, including all preprocessing, random sampling, indexing and decisions, would exceed the checked statements.

## Reproducing the review

I re-elaborated `Charges`, `ProbeCost`, `Phase`, `Envelope`, `Metered`, `Randomized`, `ScheduleSetup`, `ScheduleKernels` and `SelectorBits` with Lean 4.37.0-rc1 against the built dependencies. The following client was checked separately. Its listed declarations and both principal declarations reported only `propext`, `Classical.choice` and `Quot.sound`. Axiom checks concern logical dependencies. They do not certify completeness of an arithmetic model.

Run from the project directory after dependency setup.

```sh
lake build KE01.Metered
lake env lean --stdin <<'LEAN'
import KE01.Metered

noncomputable section
open Matrix Finset KE01 KE01.Power KE01.TracePower KE01.Schedule
open scoped Classical
namespace MeteredAudit

def q (η : ℝ) := logPower (ChainCost.delta η) + 11
def c (η : ℝ) := 4 * ceilingCoefficient η * 13^q η

theorem stored {n : ℕ} (s : Coordinates n n)
    (hs : ∀ i j (h : j ∈ s.slot i), s.value i j h ≠ 0) :
    nnz s.mat = ∑ i, (s.slot i).card := by
  unfold nnz rowWidth
  refine sum_congr rfl fun i _ => congrArg Finset.card ?_
  ext j
  by_cases h : j ∈ s.slot i
  · simp [Coordinates.mat,h,hs i j h]
  · simp [Coordinates.mat,h]

theorem on_coordinates {n k : ℕ} {ε η κ : ℝ} (s : Coordinates n n)
    (hs : ∀ i j (h : j ∈ s.slot i), s.value i j h ≠ 0) (b : Vec n)
    (hk : 1 ≤ k) (hkn : k < n) (hA : IsUnit s.mat.det)
    (hκ : 1 ≤ κ) (htail : sv s.mat k ≤ κ*sv s.mat (n-1))
    (he : 0 < ε) (he' : ε < 1/2) (hη : 0 < η)
    (hr : κ ≤ (k:ℝ)^(2/3-η)) :
    let r := (prepare b hk hkn hA hκ htail he he').solver
    let P := fun x => len2 ((s.apply x).val - b) ≤ ε^2 * len2 b
    r.erase.Safe P ∧
    99/100 ≤ r.erase.mass (fun z => ∃ x, z = some x ∧ P x) ∧
    r.Within (c η * (logScale s.mat ε)^q η *
      (((∑ i, (s.slot i).card : ℕ):ℝ)*κ + (k:ℝ)^3)) := by
  intro r P
  have hp : P = (fun x => len2 (s.mat *ᵥ x - b) ≤ ε^2 * len2 b) := by
    funext x
    simp only [P,Coordinates.apply_spec]
  rw [hp,← stored s hs]
  obtain ⟨ha,hb,hc⟩ := sparse_cubic b hk hkn hA hκ htail he he' hη hr
  refine ⟨ha,hb,hc.mono ?_⟩
  have hn := normalizer_spec hkn hA htail
  have hX := (prepare b hk hkn hA hκ htail he he').X_one
  unfold Input.X logScale at hX
  dsimp only [prepare] at hX
  rw [hn.2.2.2.2.2] at hX
  have hl : 0 ≤ logScale s.mat ε := by unfold logScale; linarith
  have hcoef : 0 ≤ ceilingCoefficient η := by
    have := coefficient_nonneg 2000000 (ChainCost.delta η)
    unfold ceilingCoefficient
    positivity
  unfold globalWork c q
  rw [mul_pow]
  have hNN := mul_nonneg (Nat.cast_nonneg (nnz s.mat)) (zero_le_one.trans hκ)
  linarith only [mul_nonneg (mul_nonneg hcoef
    (by positivity : 0 ≤ (13:ℝ)^(logPower (ChainCost.delta η)+11) *
      (logScale s.mat ε)^(logPower (ChainCost.delta η)+11))) hNN]

theorem no_output_charge {n j : ℕ} (d : Input n) (hj : Reached d.A j)
    (z : d.Draw hj) (h : ¬ (d.bank hj).clear z.1) :
    d.charge hj z = (d.trial hj).downCharge (d.trial hj).T z.1 ∧
    ¬ d.advance hj z ∧ d.accept hj z = none := by
  simp [Input.charge,Input.advance,Input.accept,h]

theorem no_later_charge {n i : ℕ} (D : Trial n) (a : Trial.Bank n)
    (f : a.Ω → ℕ) (z : Inside a.Ω D.L n) (h : ¬ a.clear z.1.1) :
    D.addInnerCharge a i f z = f z.1.1 := by
  simp [Trial.addInnerCharge,h]

theorem blocks {L : ℕ} (h : 10 ≤ L) : 100*L+1 ≤ 2^L := by
  induction L, h using Nat.le_induction with
  | base => decide
  | succ L h ih => rw [pow_succ]; omega

theorem reserve {n N L : ℕ} (hn : n ≤ N) (hl : 10 ≤ L) :
    2*n*(100*L+1)*L + 1000*L*n + 600*L^2*N ≤ 1000*L^2*N := by
  have h : 2*(100*L+1)*L + 1000*L ≤ 400*L^2 := by nlinarith
  have hw := Nat.mul_le_mul h hn
  linarith only [hw]

#print axioms on_coordinates
#print axioms no_later_charge
#print axioms reserve
#print axioms no_output_charge
#print axioms KE01.TracePower.sparse_uniform
#print axioms KE01.TracePower.sparse_cubic
end MeteredAudit
LEAN
```
