import KE01.Budget

/-! # A terminal descent step with two explicit dimension bounds -/

noncomputable section
open Matrix Finset
namespace KE01.TracePower
open KE01.Stack
variable {Ω : Type} [Fintype Ω] {n d k L t : ℕ} {f θ u g a cap : ℝ} {A Y : Mat n}

abbrev Ends (Ω : Type) (L n : ℕ) := (Ω × RowOutcome L n) × RowOutcome L n

def endRates (Y : Mat n) (Q : Ω → Mat n) (L t : ℕ)
    (P : Ω × RowOutcome L n → Mat n) (a f : ℝ) (h : Ω × RowOutcome L n) :=
  probeRates ((rowSample Y Q a 4 f L t).tall Y h)ᵀ (P h) a 4 f L t

def endLayer (Y : Mat n) (Q : Ω → Mat n) (L t : ℕ)
    (P : Ω × RowOutcome L n → Mat n) (a f : ℝ) : Layer (Ends Ω L n) n :=
  ⟨(rowSample Y Q a 4 f L t).lift _,
    ⟨fun h => endRates Y Q L t P a f h.1 h.2.1, fun h => h.2.2⟩⟩

def endLaw (p : History Ω) (Y : Mat n) (Q : Ω → Mat n) (L t : ℕ)
    (P : Ω × RowOutcome L n → Mat n) (a f : ℝ) : History (Ends Ω L n) :=
  branch (branch p (fun h => experiment (rowRates Y Q a 4 f L t h)))
    (fun h => experiment (endRates Y Q L t P a f h))

theorem end_total (p : History Ω) (Y : Mat n) (Q : Ω → Mat n) (L t : ℕ)
    (P : Ω × RowOutcome L n → Mat n) (a f : ℝ) :
    totalMass (endLaw p Y Q L t P a f) = totalMass p :=
  (branch_total _ _ (fun _ => experiment_total _)).trans
    (branch_total _ _ (fun _ => experiment_total _))

omit [Fintype Ω] in
theorem dual_unpad (R : Saved Ω n) (X : Mat n) (h : Ω) {m : ℕ} (S : Rect m n)
    (ha : Approx (R.tall X h)ᵀ (S * (R.tall X h)ᵀ) u) :
    Approx (R.short X h)ᵀ (R.short X h * Sᵀ)ᵀ u := by
  intro x
  have he : R.tall X h = pad (R.z h) * R.short X h :=
    ((R.r h).pad_sample (R.z h) X).symm
  have hx : (pad (R.z h))ᵀ *ᵥ (pad (R.z h) *ᵥ x) = x := by
    rw [mulVec_mulVec, pad_gram, one_mulVec]
  simpa only [Stack.ridge, he, transpose_mul, transpose_transpose,
    ← mulVec_mulVec, pad_len, hx] using ha (pad (R.z h) *ᵥ x)

def SizeOk (U : Layer Ω n) (h : Ω) (cap : ℝ) : Prop :=
  (selected (U.row.z h) : ℝ) ≤ cap ∧ (selected (U.col.z h) : ℝ) ≤ cap

/-- Success on both dimensions, with the cumulative probability of
discarded paths bounded by two applications of Markov's inequality. -/
theorem two_caps (p : History Ω) (U : Layer Ω n) {δ : ℝ} (hc : 0 < cap)
    (hr : p.avg (fun h => (selected (U.row.z h) : ℝ)) ≤ δ*cap)
    (hz : p.avg (fun h => (selected (U.col.z h) : ℝ)) ≤ δ*cap) :
    ∃ q : History Ω, Dominated q p ∧ totalMass p - 2*δ ≤ totalMass q ∧
      ∀ h, 0 < q.mass h → SizeOk U h cap := by
  let R := fun h => (selected (U.row.z h) : ℝ)
  let C := fun h => (selected (U.col.z h) : ℝ)
  let s := capLaw p R cap
  let q := capLaw s C cap
  have hs : Dominated s p := cap_mono _ _ _
  have hq : Dominated q s := cap_mono _ _ _
  have h₁ : totalMass p - δ ≤ totalMass s := cap_loss hc (fun _ => Nat.cast_nonneg _) hr
  have h₂ : totalMass s - δ ≤ totalMass q := cap_loss hc (fun _ => Nat.cast_nonneg _)
    ((hs.avg C (fun _ => Nat.cast_nonneg _)).trans hz)
  refine ⟨q,hq.trans hs,by linarith only [h₁,h₂],?_⟩
  intro h hh
  exact ⟨(cap_pos (hh.trans_le (hq h))).2,(cap_pos hh).2⟩

def endWork (U : Layer Ω n) (Y : Mat n) (h : Ω) : ℝ :=
  1 + (selected (U.row.z h) : ℝ) + selected (U.col.z h) +
    nnz (U.core Y h) + (selected (U.col.z h) : ℝ)^2

omit [Fintype Ω] in
theorem SizeOk.work {U : Layer Ω n} {h : Ω} (hs : SizeOk U h cap) (hc : 1 ≤ cap) (Y : Mat n) :
    endWork U Y h ≤ 5*cap^2 := by
  have hsize {m d : ℕ} (X : Rect m d) : nnz X ≤ m*d := by
    calc
      _ ≤ ∑ _i : Fin m, d := sum_le_sum fun i _ => by
        simpa only [Fintype.card_fin, rowWidth] using card_le_univ (univ.filter fun j => X i j ≠ 0)
      _ = _ := by simp
  have hb : (nnz (U.core Y h) : ℝ) ≤ (selected (U.row.z h):ℝ) * selected (U.col.z h) := by
    exact_mod_cast hsize (U.core Y h)
  obtain ⟨hr,hc'⟩ := hs
  have hcap : 0 ≤ cap := by linarith
  unfold endWork
  nlinarith only [hc,hr,hc', hb.trans (mul_le_mul hr hc' (by positivity) hcap),
    pow_le_pow_left₀ (show 0 ≤ (selected (U.col.z h):ℝ) by positivity) hc' 2]

set_option maxHeartbeats 800000 in
/-- Terminal sample on the masked endpoint. The actual probability
law branches first on the row probes, then on the column probes.
Both dimension caps and the terminal work estimate hold simultaneously. -/
theorem terminal_step (hd : 0 < d) (hN : n ≤ k*d ∨ nnz A ≤ k*d^2)
    (hY : Y = endpoint A d k) (hk : 1 ≤ k) (hscale : d * sv A k ^ 2 ≤ 4*u)
    (p : History Ω) (Q : Ω → Mat n) (P : Ω × RowOutcome L n → Mat n)
    (hu : 0 < u) (ha : a^2 = 4*u) (ht : 0 < θ)
    (hQ : ∀ h, 0 < p.mass h → Accuracy Y (Q h) (4*u) θ)
    (hP : ∀ h : Ω × RowOutcome L n, 0 < p.mass h.1 →
      let B := rowSample Y Q a 4 f L t
      Approx Y (B.short Y h) u → Accuracy (B.tall Y h)ᵀ (P h) (4*u) θ)
    (hs : θ^2 * (n+n : ℕ) ≤ 1/400) (hL : 10 ≤ L) (hn : n ≤ 2^L)
    (hf : (1/4)^t ≤ f) (hf' : f ≤ 1) (hfn : (n:ℝ)*f ≤ 1) :
    let U := endLayer Y Q L t P a f
    ∃ q : History (Ends Ω L n),
      Dominated q (endLaw p Y Q L t P a f) ∧
      totalMass p - 6*allowance L ≤ totalMass q ∧ U.Valid q Y u 4 f L ∧
      ∀ w, 0 < q.mass w → 0 < p.mass w.1.1 ∧ SizeOk U w (finalCap k L) ∧
        endWork U Y w ≤ 5*(finalCap k L)^2 := by
  intro U
  have hg : (1:ℝ) ≤ 4 := by norm_num
  obtain ⟨r,hdom,hb,hB⟩ := row_step Y p Q hu hg ha ht hQ hs hL hn hf hf'
  let B := rowSample Y Q a 4 f L t
  obtain ⟨c,hdom',hb',happ,hbit,_⟩ := conditional_live (branch p r)
    (fun h => (B.tall Y h)ᵀ) P hu hg ha ht
    (fun h hh => hP h (branch_pos hh).1 (hB.approx h hh)) hs hL hn hn hf hf'
  let s := branch (branch p r) c
  have hr : totalMass p - 2*allowance L ≤ totalMass (branch p r) :=
    branch_loss (mul_nonneg (by norm_num) (allowance_nn _)) hb
  have hc : totalMass (branch p r) - 2*allowance L ≤ totalMass s :=
    branch_loss (mul_nonneg (by norm_num) (allowance_nn _)) hb'
  have hU : U.Valid s Y u 4 f L :=
    ⟨hB.lift c,fun w hw => dual_unpad B Y w.1 (U.col.sel w) (happ _ _ (branch_pos hw).2)⟩
  have hf0 : 0 < f := lt_of_lt_of_le (by positivity) hf
  have hbit' (h) (i) : (c h).avg (fun w => bit (w.2 i)) ≤
      multiplier L 4 * score (diagonal (B.mul h) * endpoint A d k)ᵀ (4*u) i + 4*f := by
    rw [← hY]
    exact hbit h i
  have hrate (i) : (branch p r).avg (fun h => bit (B.z h i)) ≤
      multiplier L 4 * score (endpoint A d k) (4*u) i + 4*f := by
    rw [← hY]
    exact hB.rate i
  obtain ⟨hrow,hcol⟩ := final_counts hd hN (branch p r) c B.z (fun _ w => w.2)
    (by positivity) hscale (multiplier_nn L hg) (show 0 ≤ 4*f by positivity)
    hB.weight hrate hbit'
  have hbudget := terminal_budget hk hL hfn
  have hrows : s.avg (fun h => (selected (U.row.z h):ℝ)) ≤ allowance L * finalCap k L :=
    (branch_old (branch p r) c (fun a => (selected (B.z a):ℝ)) (fun _ => Nat.cast_nonneg _)).trans
      (hrow.trans hbudget)
  have hcols : s.avg (fun h => (selected (U.col.z h):ℝ)) ≤ allowance L * finalCap k L := by
    unfold s
    rw [branch_avg]
    exact hcol.trans hbudget
  obtain ⟨q,hq,hdrop,hsize⟩ := two_caps s U (finalCap_pos hk hL) hrows hcols
  have h1 : 1 ≤ finalCap k L := by
    have hL' : (1:ℝ) ≤ L := by exact_mod_cast (by omega : 1 ≤ L)
    exact one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hL')) (by exact_mod_cast hk)
  refine ⟨q,hq.trans (Dominated.branch_mono
    (Dominated.branch_mono (fun _ => le_rfl) hdom) hdom'),?_,hU.shrink hq,?_⟩
  · linarith only [hr,hc,hdrop]
  intro w hw
  exact ⟨(branch_pos (branch_pos (hw.trans_le (hq w))).1).1,hsize w hw,
    (hsize w hw).work h1 Y⟩

end KE01.TracePower
