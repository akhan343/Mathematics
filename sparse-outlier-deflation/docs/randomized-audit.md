# Semantic audit of the randomized chain

**Verdict.** `KE01.TracePower.sparse_success` in [Randomized.lean](../lean/KE01/Randomized.lean) proves the physical residual and at least 0.99 probability of a successful return for the specified adaptive algorithm when $1\le k<n$. It includes an explicit input normalization and the outer loop. The reviewed modules also prove a recurrence for applying the generated compressed inverses on every outcome. The theorem has no arithmetic charge in its conclusion. Establishing the worst-case cost in [chain.tex](../chain.tex) requires additional work. Even the paper's full arithmetic estimate leaves some [KE-01](https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/main/linear-systems-and-elimination/KE-01/README.md) inputs uncovered.

A Codex agent reviewed the sampling, concentration, recursive inverse and execution modules on 29 December 2026. I also wrote the separate Lean client checks below. I contributed the `Schedule*` modules in this project. I treat their interfaces as dependencies here and make no claim of independent review of my own modules. This is an AI review within the project. It complements the earlier [semantic snapshot](semantics.md) and the [review of the conventional proof](chain-review.md). The snapshot predates the adaptive law and the trace-moment argument.

## Input, scale and quantifiers

The index `sv A k` denotes the $(k+1)$st singular value, and `sv A (n-1)` the smallest. `len2` denotes squared Euclidean length. No symmetry, spectral gap, row bound, singular-vector oracle or flat tail is assumed. `Trial.ofReached` and `Trial.context_of_reached` specialize the construction for $1\le k<n$, a nonsingular normalized real matrix, the supplied tail promise, $\kappa\ge1$, $0<\varepsilon<1/2$, and an outer trial index $l$ that satisfies `Power.Reached`. The right-hand side is unrestricted. The paper uses a separate route for $k=0$.

* `Normalized` requires maximum absolute entry one. `Power.normalize` and `scaled_residual` justify a common positive scaling of the matrix and right-hand side. Neither result charges for finding or applying the scaling.
* `Reached A l` says a nonzero Rayleigh witness exists for every earlier scale. It is a path invariant. `reached_zero` supplies its initial case and `reached_succ` uses an actual witness from `Advance`. The algorithm need not decide this predicate. `trial_bounds` holds even after inaccurate estimates. This prevents a large uncharged number of scale advances driven by random errors.
* `D.J` is the terminal ascent length inside a single trial. It differs from $l$. The terminal descent uses $J+1$ shifts including both endpoints. The interior descent has $T$ steps. `Trial.Context` alone does not identify the supplied $\kappa,\varepsilon$ or force all the canonical parameter choices. Use the `ofReached` specialization for that inference.

## Probability and the samples being counted

Let $e_L=1/(10^8 L^6)$. The lower bound in `Trial.probability` is
$$
\Pr[\texttt{pass}]\ \ge\ 1-[6(J+1)+5T] e_L.
$$
This is the original probability law with total mass one. The lower bound applies to a joint event over the entire sampling sequence. The theorem takes a `Built` derivation. In isolation this argument would require users to supply accurate probe inverses. `Trial.execute` constructs the derivation for `D.experiment` from `Context`. No successful sample or high-probability event is among the hypotheses of that construction.

| Component | What I checked |
| --- | --- |
| `StackProbe`, `SampleStep` | Each of $100L+1$ independent blocks contains 256 independent sign probes. For a fixed matrix and symmetric relative-order approximate inverse, the coordinate failure bound is $(11/16)^{100L+1}$. The per-coordinate second moment of the ideal probe equals the ridge score. Zero scores are covered without division by the score. The column probe on a padded stack has sign dimension $3n$, covered by the tolerance hypothesis in `Trial`. |
| `Rates.law`, `probe_bits` | Given all probe signs the selector distribution is the product of the rounded Bernoulli masses. A rate $4^{-j}$ is implemented by testing $2j$ fair bits for all zero and has selected multiplier $2^j$. The proof gives at most $10L$ bits per coordinate for $t=5L$, including the deterministic $j=0$ case. It identifies the pushforward of each conditional law. There is no need for a primitive that samples arbitrary real probabilities. |
| `TracePower`, `BernoulliTrace`, `RidgeConcentration` | The whitening factor is an analytical witness. The rank-one flip proof uses the full product measure. For $p_i=1$ the flipped-out state has zero mass, so no small-leverage hypothesis is needed on a deterministic draw. With $D=10L$ and $a=1/(1000L)$ the moment recurrence gives tail $d(48Da)^D$ in dimension $d\le 2^L$. Here $48Da=0.48$. The trace bound controls all quadratic forms simultaneously, and whitening transfers it to the original ridge form. This proves the required concentration directly, as in [concentration.tex](../concentration.tex). |
| `Conditional`, `PairedStep`, `Interior` | A new row outcome precedes the shared column draw. The latter depends on the prefix and new row outcome. Its law uses both blocks of the stack. `joint_unpad` transfers the joint comparison to the actual packed rows. The resulting `Transfers` has factors 91 and 3 at the coarser shift. The common column draw controls cross terms as well as both diagonal blocks. |
| `TerminalStep`, `Budget`, `Adaptive` | Each sketch loses at most $2e_L$ for probes and concentration together. The two terminal dimension caps contribute at most $2e_L$ more. The single interior work cap contributes $e_L$. Thus the losses per terminal and interior stage are respectively $6e_L$ and $5e_L$. The constants in the actual size tests are $10^{30}L^{10}$ times $k$ or $B^{4i+6}(N/\rho_i+k^2)$ as appropriate. |

The expectation argument survives adaptive selection. `History.avg` sums unnormalized masses. `conditional_live` keeps a dominated submeasure and `survivors_weight` bounds the retained squared scaling by one in expectation. Removing a later event cannot increase the unnormalized integral of a nonnegative cost. Conditioning on future success could invalidate this estimate. For example, conditioning a Bernoulli draw with probability $1/4$ on being selected would give squared weight 4, whereas the unnormalized weighted contribution is one. The proofs of `paired_step`, `edge_step` and `terminal_step` consistently use the latter convention. `Dominated.event` returns the resulting mass bound to the original law.

## Generated inverse and physical output

`LiveCode` uses the preceding raw inverse at the coarser shift. At a terminal step it first refines against the masked matrix. At each interior step the new column operator uses a stack that already includes the new rows. Its readiness proof requires the row comparison on the current prefix, which has already been proved on the live histories. The data dependency is acyclic. `innerCore` uses the same new column selector on the previous row block and the new row block. Its two Woodbury switches alternate with two fixed Chebyshev refinements. The high-accuracy relative error is $2^{-200L}$.

There are three distinct notions of success here.

1. `Stage.pass` includes universally quantified quadratic-form comparisons. It is an analytical event. The `DecidablePred` needed to state its probability can be classical. No implementation of a membership test is justified or required.
2. `Bank.clear` tests the dimension and support caps. `Valid.clear` proves that every passing history clears them. `Valid.fits` gives the cap inequalities on **all** clear histories, even if the spectral approximations fail.
3. The solver accepts by evaluating a physical residual. The separate client `auditOutput` below checks the generated raw inverse against `Recursive.answer_correct` and `Power.trial_failure` directly. On any fixed passing sampling history, a fresh sign block advances soundly or gives a candidate with squared residual at most $\varepsilon^2\|b\|^2$, except for mass at most $e_L$. It covers the equality case $s=\sigma_n^2$ by the valid solve bound.

A good sampling outcome at an early scale can legitimately trigger continuation. The sharp loss bound, together with `losses_le`, leaves room for the additional power-test event, giving at most $100L e_L$ loss per reached trial. One must carry that sharper bound through the outer loop. Repeating a flat 0.99 estimate across trials would be insufficient. The client rounds down only for the separate sampling sanity check.

The library adds this averaging step in `Outer.lean`. `Input.law` uses a fresh independent block of $1000L$ sign vectors after the sampling experiment. Its total mass is one. `Input.rejected` means that continuation fails and no candidate is accepted. The solver gives continuation priority if both tests succeed. `Input.sound` assures the prescribed squared physical residual for any accepted candidate, including on histories with bad spectral approximations. `Input.risk_bound` proves that rejection at outer index $l$ costs at most
$$
\frac{1}{100(l+1)}-\frac{1}{100(l+2)}.
$$
The right side telescopes. Neither the power test nor the arithmetic cost analysis calls a singular value oracle. The eigenvalue used in the spectral split is an existence witness in the proof.

In [Randomized.lean](../lean/KE01/Randomized.lean), `Run` is a finite branching tree. Each internal node carries a finite normalized probability law and a continuation for each outcome. `Run.mass` averages an indicator over this tree. It counts a failed return as `none`, preserving its probability. `Run.Safe` requires correctness on every branch that returns a vector, including branches of zero mass. `Input.loop` tries continuation first. Its well-founded measure `limit - j` uses the condition number only for termination. The branch that determines continuation depends solely on the size checks and computed Rayleigh test. `Input.failure` charges at most the next risk to continuation and the one-step risk difference to rejection. This proves the failure bound at the root without assuming independence of the outcomes of successive reached trials.

`Input.randomized` handles normalized data. `TracePower.prepare` uses the reciprocal maximum entry magnitude and `TracePower.sparse_success` applies the residual equivalence to the specified original $A,b$. The additional client `auditFull` checks that the normalized solver theorem alone can also be instantiated directly using the scaling witness from `Power.normalize`. Existence of that witness is sufficient for this client test. The library gives the stronger direct statement with a fixed normalization rule.

## Arithmetic and scope of the claim

`Code.Valid` proves that each evaluation realizes its declared matrix and charges at most its declared cost. I checked the following operation counts from the formulas. A stored nonzero contributes one multiply and one accumulation. For $J$ of size $m\times r$, a shifted Gram application uses $4\operatorname{nnz}(J)+2r$ slots, and a Woodbury switch adds $4\operatorname{nnz}(J)+2m+1$ to its inverse call. In dimension $p$, a rolling refinement step uses both callbacks, three vector scalings, three additions or subtractions and eleven scalar slots. The initialization and normalization fit the bound $(b+1)(c_G+c_Q+16p+32)$ for degree $b$. The denominators are independent of probe success. `Recursive.exact` charges $2r^2$ to **apply** an already stored terminal inverse.

`Trial.Valid.edges` in `Execution.lean` establishes the recurrence for every history, with the actual compact nonzero counts and selected dimensions. The terminal square is included and the common column dimension is counted twice on interior edges. `descend_work` uses $B\ge (2\,000\,000 L)^2$ and a square root of the adjacent shift ratio. I found no step charging a full $n$-dimensional matrix product inside the recursive compressed application. The zero-padded arrays in the law occur in generating probes. Their dimensions should still be charged in construction.

These points limit what follows from this audit.

* `Work.ops` is a mathematical field-operation account. The proof does not extract costs from Lean evaluation. `Code.mat` can be dense, and using it literally in the sampler would forfeit the claimed cost. An implementation must evaluate the callbacks, reuse the computed vectors and stored transposes, and assemble compressed entries by a sparse coordinate scan. In particular `encode` is a specification of an existing support. A literal scan of all $n^2$ positions can be too expensive.
* The history law describes a full experiment, even past a violated cap. A worst-case implementation must check each size cap **before** an expensive inversion or subsequent use. Merely verifying that a completed history clears its caps with high probability does not bound the cost of rejected prefixes. The proof of application costs alone leaves preprocessing, sparse assembly, cap tests, random-bit generation, median selection, threshold searches and early termination to be accounted for.
* The law in `LiveCode` pads raw row blocks to $n$ rows for the column probes. The separate completed-ladder accounting permits other row dimensions, including a compact stack. Equality of ridge comparisons under padding is weaker than an identity of charged executions. One must instantiate the count with the generated objects or give a separate compatible upper bound. A supplied setup sum is still an additive assumption on the missing work.
* The terminal inverse uses a positive shifted Gram. An independent cubic inversion routine can realize that map. The paper invokes Schur-complement inversion at a general attained exponent. A direct proof of an application bound or of a cubic implementation does not certify the construction at every such exponent.
* For fixed $\eta>0$ the paper gives the uniform upper bound $\widetilde O_\eta(N\kappa+k^{\omega_0}+\kappa k^{7/3+\eta})$. The last term is absorbed if $\kappa\le k^{\omega_0-7/3-\eta}$. This condition need not hold on KE-01 inputs. No lower bound on arbitrary randomized algorithms follows from the extra term.


## Reproducing the independent checks

I re-elaborated the source of `Randomized`, `Execution`, `LiveCode`, `Built`, `Adaptive`, `ChainTrace`, `ChainScale`, `SampleStep`, `SelectorBits`, `RidgeConcentration`, `BernoulliTrace`, `TracePower`, `Outer`, `Conditional`, `PairedStep`, `Interior`, `TerminalStep`, `Budget`, `ProbeOps`, `Operator`, `Recursive`, `RefineKernel`, `Output` and `Power` using `lake env lean` on each respective source in the pinned Lean 4.37.0-rc1 environment. This trusts existing dependency objects. These tests complement the package-wide build and axiom scan. The declarations printed below reported only `propext`, `Classical.choice` and `Quot.sound` in their transitive axiom sets.

Run the following from the project directory after fetching the pinned dependencies and building `KE01.Randomized` and `KE01.SelectorBits`. The client deliberately combines the lower-level theorems directly. In the second check, the hypotheses identifying the initial shift and tolerance follow from the canonical trial choice and `Power.budget_spec`.

```sh
lake env lean --stdin <<'LEAN'
import KE01.Randomized
import KE01.SelectorBits

open scoped Classical
open KE01 KE01.Power KE01.TracePower KE01.TracePower.Trial KE01.Recursive
noncomputable section

theorem audit {n l : ℕ} {D : Trial n} (c : D.Context l) :
    let a := D.experiment
    totalMass a.p.law = 1 ∧
    99/100 ≤ ∑ w with a.p.pass w, a.p.law.mass w ∧
    ∀ w, (D.raw a.p 0 0 a.f w).Valid ∧
      Schedule.Edges D.B D.R D.T (a.p.slots w) (a.times w) ∧
      (a.clear w → Schedule.Caps D.B D.R D.T D.L (nnz D.A) D.k (a.p.slots w)) ∧
      (a.p.pass w → a.clear w ∧
        Accurate (Switch.primal D.A D.baseShift) (D.raw a.p 0 0 a.f w).mat (theta D.L)) := by
  intro a
  have h : D.Valid a 0 0 := Trial.execute c
  obtain ⟨ht, hp, _⟩ := D.probability h.built
  refine ⟨ht, le_trans ?_ hp, fun w =>
    ⟨h.realized.raw_valid c w, h.edges w, ?_, fun hw => ⟨h.clear w hw, ?_⟩⟩⟩
  · have hL : 1 ≤ (D.L:ℝ) := by exact_mod_cast c.scales.budget
    have h₀ : (0:ℝ) < D.L := by linarith
    have h₁ : (D.losses 0 0:ℝ) ≤ 100 * (D.L:ℝ) := by
      exact_mod_cast (Nat.le_succ _).trans D.losses_le
    have h₂ : (D.L:ℝ) ≤ (D.L:ℝ)^6 := by
      simpa using pow_le_pow_right₀ hL (by decide : 1 ≤ 6)
    rw [allowance, mul_one_div, le_sub_comm, div_le_iff₀ (by positivity)]
    linarith
  · intro hw
    exact ⟨fun i hi => (h.fits w hw).1 i (Nat.zero_le _) hi, (h.fits w hw).2⟩
  · have hq := h.realized.raw_correct c w hw
    rw [D.zero_shift 0 (Nat.zero_le _), v, ρ, Schedule.rhoN_start D.B D.Rgt.le,
      Nat.cast_one, mul_one] at hq
    exact hq

#print axioms audit
#print axioms Trial.context_of_reached
#print axioms Trial.probability
#print axioms Trial.execute
#print axioms Rates.ridge_sampling
#print axioms probe_bits
#print axioms trial_failure
#print axioms answer_correct
#print axioms Recursive.trial_result
#print axioms Power.success_union
#print axioms Input.risk_bound
#print axioms Input.full
#print axioms Input.sound
#print axioms Input.next

open Matrix
theorem auditOutput {n l : ℕ} {D : Trial n} (c : D.Context l)
    (hr : Reached D.A l) {κ ε : ℝ} (hk : 1 ≤ κ)
    (hs : D.baseShift = Recursive.baseShift (scale n l) κ)
    (ht : theta D.L ≤ ε) (b : Vec n) :
    let a := D.experiment
    let s := scale n l
    ∀ w, a.p.pass w →
      let q := D.raw a.p 0 0 a.f w
      let x := (answer D.A q κ D.L b).val
      (∀ z, continueTrial D.A q s κ D.L z → Reached D.A (l+1)) ∧
      (∑ z with ¬continueTrial D.A q s κ D.L z ∧
        ε^2 * len2 b < len2 (D.A *ᵥ x - b),
          (Stack.draws (1000*D.L) n).mass z) ≤ allowance D.L := by
  intro a s w hw q x
  have H := (audit c).2.2 w
  have hq := (H.2.2.2 hw).2
  rw [hs] at hq
  have hp : 0 < s := scale_pos c.scales.pos l
  refine ⟨fun _ hz => reached_succ hr hz, ?_⟩
  by_cases ha : s ≤ sv D.A (n-1)^2
  · have he : len2 (D.A *ᵥ x - b) ≤ ε^2 * len2 b :=
      answer_correct D.unit hp hk c.scales.budget ht ha H.1 hq b
    simpa only [not_lt.mpr he, and_false, Finset.filter_false, Finset.sum_empty]
      using allowance_nn D.L
  · refine le_trans ?_ (trial_failure c.scales.pos hp (le_of_not_ge ha)
      c.scales.budget c.scales.dim (test_correct hp hk c.scales.budget hq))
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (fun _ hz => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hz).2.1⟩)
      (fun z _ _ => (Stack.draws _ _).nn z)

#print axioms auditOutput

theorem auditFull {n k : ℕ} (A : Mat n) (b : Vec n) {κ ε : ℝ}
    (hu : IsUnit A.det) (hk : 1 ≤ k) (hn : k < n)
    (hb : 1 ≤ κ) (ht : sv A k ≤ κ * sv A (n-1)) (he : 0 < ε) (he' : ε < 1/2) :
    ∃ (c : ℝ) (d : Input n), 0 < c ∧ d.A = c • A ∧ d.b = c • b ∧
      d.k = k ∧ d.κ = κ ∧ d.ε = ε ∧ nnz d.A = nnz A ∧
      99/100 ≤ d.solve.mass (fun y => ∃ x, y = some x ∧
        len2 (A *ᵥ x - b) ≤ ε^2 * len2 b) := by
  obtain ⟨i,j,hc,hN,hD,hZ,hT,_⟩ := normalize hn hu ht
  let c := |A i j|⁻¹
  let d : Input n := ⟨c • A, c • b, k, κ, ε, hk, hn, hD, hN, hb, hT, he, he'⟩
  refine ⟨c,d,hc,rfl,rfl,rfl,rfl,rfl,hZ,?_⟩
  have h (x : Vec n) : d.Correct x ↔ len2 (A *ᵥ x - b) ≤ ε^2 * len2 b :=
    scaled_residual A b x hc ε
  simpa only [h] using d.randomized.2

#print axioms Input.randomized
#print axioms auditFull
#print axioms KE01.TracePower.sparse_success
LEAN
```

### Snapshot

The following SHA-256 digests identify key files as reviewed. Later changes and additional modules lie outside this snapshot.

```text
5dcf6700bfbe554b9a36d489d2d3f4f3813b67e25c02104cb19ff63d593d8888  chain.tex
eadce65a6f4377981e219475592510f842ba4558eb1ccebda738968a9866c9b4  concentration.tex
b4b63ab1bcfb24d2366f8776c1f0690312bd537cecc8b8b0bfcea17124800722  lean/KE01/Built.lean
29cec5c8144e69ecc2c47a6cb7fdeb526e4a38505b708e1f55b70808a7895f0e  lean/KE01/LiveCode.lean
1c506acf90002c4559e95c12dca78186372802b36a2f11ecae1f8ffd060015e0  lean/KE01/Execution.lean
9496daebd48980c5ae0aea09c602cbd0ef2787918612d6776df18aae62aaf7df  lean/KE01/Outer.lean
c99759bf6985b3e876513684228a5887df8f9e35c4531f8ae97697f6f7cb44a0  lean/KE01/Randomized.lean
```

