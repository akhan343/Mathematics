import KE01.RowStep

/-! # Interior level with an explicit cap

The old sample is carried as part of the history. Both the primal and
dual transfer estimates and the input counts concern the compact matrices.
The Markov bound is averaged over the old live history, not reconditioned
on one particular old row sample. -/

noncomputable section
open Matrix Finset
namespace KE01.TracePower
open KE01.Stack
variable {Ω Λ : Type} [Fintype Ω] [Fintype Λ]
variable {n d k L t : ℕ} {f θ u g a ℓ cap : ℝ} {A Y : Mat n}

def Saved.sel (R : Saved Ω n) (h : Ω) := (R.r h).S (R.z h)

def packedCore (R C : Saved Ω n) (A : Mat n) (h : Ω) :=
  R.short A h * (C.sel h)ᵀ

structure Layer (Ω : Type) (n : ℕ) where
  row : Saved Ω n
  col : Saved Ω n

namespace Layer
variable (U : Layer Ω n)

def lift (Λ : Type) : Layer (Ω × Λ) n := ⟨U.row.lift Λ, U.col.lift Λ⟩

def core (A : Mat n) (h : Ω) := packedCore U.row U.col A h

structure Valid (p : History Ω) (A : Mat n) (u g f : ℝ) (L : ℕ) : Prop where
  rows : U.row.Valid p A u g f L
  dual : ∀ h, 0 < p.mass h → Approx (U.row.short A h)ᵀ (U.core A h)ᵀ u

variable {U} {p : History Ω}

theorem Valid.lift (h : U.Valid p A u g f L) (q : Ω → History Λ) :
    (U.lift Λ).Valid (branch p q) A u g f L :=
  ⟨h.rows.lift q,fun w hw => h.dual w.1 (branch_pos hw).1⟩

theorem Valid.shrink {q : History Ω} (h : U.Valid p A u g f L) (hq : Dominated q p) :
    U.Valid q A u g f L :=
  ⟨h.rows.shrink hq,fun w hw => h.dual w (hw.trans_le (hq w))⟩

end Layer

/-- One plus both sets of row and column slots, and all entries
of the two rectangular matrices seen on this edge. -/
def edgeWork (U V : Layer Ω n) (A Y : Mat n) (h : Ω) : ℝ :=
  1 + (selected (U.row.z h) : ℝ) + selected (V.row.z h) +
    2*(selected (U.col.z h) : ℝ) + nnz (U.core A h) + nnz (packedCore V.row U.col Y h)

/-- Both the primal and dual form comparisons at the coarser shift. -/
def Transfers (U V : Layer Ω n) (A Y : Mat n) (v : ℝ) (h : Ω) : Prop :=
  let C := U.core A h
  let F := packedCore V.row U.col Y h
  let D := V.core Y h
  (∀ x, Stack.ridge C v x ≤ 91 * Stack.ridge F v x ∧
      Stack.ridge F v x ≤ 91 * Stack.ridge C v x) ∧
  (∀ x, Stack.ridge Fᵀ v x ≤ 3 * Stack.ridge Dᵀ v x ∧
      Stack.ridge Dᵀ v x ≤ 3 * Stack.ridge Fᵀ v x)

def edgeMean (n N k L : ℕ) (b u g ℓ f : ℝ) : ℝ :=
  let c := multiplier L g
  let e := multiplier L ℓ
  let v := g*u
  1 + rowBound n k b v c f + rowBound n k b (ℓ*v) e f +
    2*colBound n k b v c f + entryBound N k b v v c c f + entryBound N k b v (ℓ*v) e c f

def edgeLayer (B F : Saved Ω n) (A Y : Mat n) (Q : Ω → Mat (n+n)) (a g f : ℝ) (L t : ℕ) :
    Layer (Ω × EdgeOutcome L n) n :=
  ⟨B.lift _, ⟨fun h => edgeRates B F A Y Q a g f L t h.1 h.2.1, fun h => h.2.2⟩⟩

def edgeLaw (p : History Ω) (B F : Saved Ω n) (A Y : Mat n)
    (Q : Ω → Mat (n+n)) (a g f : ℝ) (L t : ℕ) : History (Ω × EdgeOutcome L n) :=
  branch p (fun h => experiment (edgeRates B F A Y Q a g f L t h))

theorem edge_total (p : History Ω) (B F : Saved Ω n) (A Y : Mat n)
    (Q : Ω → Mat (n+n)) (a g f : ℝ) (L t : ℕ) :
    totalMass (edgeLaw p B F A Y Q a g f L t) = totalMass p :=
  branch_total _ _ (fun _ => experiment_total _)

omit [Fintype Ω] in
theorem edgeWork_nn (U V : Layer Ω n) (A Y : Mat n) (h : Ω) : 0 ≤ edgeWork U V A Y h := by
  unfold edgeWork
  positivity

omit [Fintype Ω] [Fintype Λ] in
theorem edgeWork_lift (U V : Layer Ω n) (A Y : Mat n) (h : Ω × Λ) :
    edgeWork (U.lift Λ) (V.lift Λ) A Y h = edgeWork U V A Y h.1 := rfl

omit [Fintype Ω] [Fintype Λ] in
theorem transfers_lift (U V : Layer Ω n) (A Y : Mat n) (u : ℝ) (h : Ω × Λ) :
    Transfers (U.lift Λ) (V.lift Λ) A Y u h ↔ Transfers U V A Y u h.1 := Iff.rfl

/-- A fresh adaptive shared column draw and cap. The cost bound here is
the exact expression in edgeMean. The schedule is handled separately. -/
theorem edge_step (hd : 0 < d) (hN : n ≤ k*d ∨ nnz A ≤ k*d^2)
    (hY : Y = A ∨ (Y = endpoint A d k ∧ d * sv A k ^ 2 ≤ g*u))
    (p : History Ω) (B : Saved Ω n) (V : Layer Ω n)
    (hB : B.Valid p A u g f L) (hV : V.Valid p Y (g*u) ℓ f L)
    (Q : Ω → Mat (n+n)) (hu : 0 < u) (hg : 1 ≤ g) (hl : 1 ≤ ℓ) (ha : a^2 = g*u)
    (ht : 0 < θ)
    (hQ : ∀ h, 0 < p.mass h →
      Accuracy (join (B.tall A h) (V.row.tall Y h))ᵀ (Q h) (g*u) θ)
    (hs : θ^2 * (n+(n+n) : ℕ) ≤ 1/400) (hL : 10 ≤ L) (hn : n+n ≤ 2^L)
    (hf : (1/4)^t ≤ f) (hf' : f ≤ 1)
    (hc : 0 < cap)
    (hbudget : edgeMean n (nnz A) k L (sv A k^2) u g ℓ f ≤ allowance L * cap) :
    let U := edgeLayer B V.row A Y Q a g f L t
    let W := V.lift (EdgeOutcome L n)
    ∃ q : History (Ω × EdgeOutcome L n),
      Dominated q (edgeLaw p B V.row A Y Q a g f L t) ∧
      totalMass p - 3*allowance L ≤ totalMass q ∧ U.Valid q A u g f L ∧
      W.Valid q Y (g*u) ℓ f L ∧
      ∀ w, 0 < q.mass w → Transfers U W A Y (g*u) w ∧ edgeWork U W A Y w ≤ cap := by
  intro U W
  have hY' : Y = A ∨ Y = endpoint A d k := hY.imp_right And.left
  obtain ⟨q,hdom,hb,hjoint,hcol,hentry⟩ := paired_step hd hN hY' p B V.row
    hB.weight hV.rows.weight Q hu hg ha ht hQ hs hL hn hf hf'
  have hv : 0 < g*u := mul_pos (by linarith) hu
  have huv : u ≤ g*u := le_mul_of_one_le_left hu.le hg
  have hlv : 0 < ℓ*(g*u) := mul_pos (by linarith) hv
  have hf0 : 0 < f := lt_of_lt_of_le (by positivity) hf
  have hX : ∀ x, len2 ((A - Y) *ᵥ x) ≤ 2 * (g*u) * len2 x := by
    intro x
    rcases hY with h|⟨h,hv'⟩
    · rw [h, sub_self, zero_mulVec, len2_sum]
      simp only [Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, sum_const_zero]
      exact mul_nonneg (mul_nonneg (by norm_num) hv.le) (len2_nonneg _)
    · rw [h]
      exact ((endpoint_structure hd hN).1 x).trans
        (mul_le_mul_of_nonneg_right (by linarith only [hv']) (len2_nonneg _))
  have hC := hentry A B (g*u) (multiplier L g) (4*f) (Or.inl rfl)
    hv (multiplier_nn L hg) (by positivity) hB.rate
  have hF := hentry Y V.row (ℓ*(g*u)) (multiplier L ℓ) (4*f) (Or.inr rfl)
    hlv (multiplier_nn L hl) (by positivity) hV.rows.rate
  have hB' : U.row.Valid (branch p q) A u g f L := hB.lift q
  have hV' : W.Valid (branch p q) Y (g*u) ℓ f L := hV.lift q
  have hmean : (branch p q).avg (edgeWork U W A Y) ≤
      edgeMean n (nnz A) k L (sv A k^2) u g ℓ f := by
    unfold edgeWork
    rw [History.add, History.add, History.add, History.add, History.add, History.scale]
    refine add_le_add (add_le_add (add_le_add (add_le_add (add_le_add
      ((branch p q).const zero_le_one) (hB'.row_count hd hN (Or.inl rfl) hu hg))
      (hV'.rows.row_count hd hN hY' hv hl)) (mul_le_mul_of_nonneg_left ?_ (by norm_num))) ?_) ?_
    · rw [branch_avg]
      exact hcol
    · rw [branch_avg]
      exact hC
    · rw [branch_avg]
      exact hF
  let r := capLaw (branch p q) (edgeWork U W A Y) cap
  have hr : Dominated r (branch p q) := cap_mono _ _ _
  have hdrop := cap_loss hc (edgeWork_nn U W A Y) (hmean.trans hbudget)
  have hmass : totalMass p - 2*allowance L ≤ totalMass (branch p q) :=
    branch_loss (mul_nonneg (by norm_num) (allowance_nn _)) hb
  have hgood (w) (hw : 0 < r.mass w) :
      Joint (U.row.short A w) (W.row.short Y w) (U.col.sel w) u :=
    hjoint _ _ (branch_pos (hw.trans_le (hr w))).2
  have hV'' := hV'.shrink hr
  have hB'' := hB'.shrink hr
  refine ⟨r,hr.trans (Dominated.branch_mono (fun _ => le_rfl) hdom),?_,
    ⟨hB'', fun w hw => (hgood w hw).block⟩,hV'',?_⟩
  · exact (show totalMass p - 3*allowance L ≤ totalMass (branch p q) - allowance L
      by linarith only [hmass]).trans hdrop
  intro w hw
  exact ⟨⟨primal91 hv huv hX (hgood w hw) (hB''.approx w hw) (hV''.rows.approx w hw),
    dual huv (hgood w hw) (hV''.dual w hw)⟩,(cap_pos hw).2⟩

abbrev Inside (Ω : Type) (L n : ℕ) := (Ω × RowOutcome L n) × EdgeOutcome L n

def earlier (V : Layer Ω n) (L : ℕ) : Layer (Inside Ω L n) n :=
  (V.lift (RowOutcome L n)).lift (EdgeOutcome L n)

def interiorLayer (A Y : Mat n) (V : Layer Ω n) (Q : Ω → Mat n) (L t : ℕ)
    (P : Ω × RowOutcome L n → Mat (n+n)) (a g f : ℝ) : Layer (Inside Ω L n) n :=
  edgeLayer (rowSample A Q a g f L t) (V.row.lift _) A Y P a g f L t

def interiorLaw (p : History Ω) (A Y : Mat n) (V : Layer Ω n) (Q : Ω → Mat n) (L t : ℕ)
    (P : Ω × RowOutcome L n → Mat (n+n)) (a g f : ℝ) : History (Inside Ω L n) :=
  edgeLaw (branch p (fun h => experiment (rowRates A Q a g f L t h)))
    (rowSample A Q a g f L t) (V.row.lift _) A Y P a g f L t

theorem interior_total (p : History Ω) (A Y : Mat n) (V : Layer Ω n) (Q : Ω → Mat n) (L t : ℕ)
    (P : Ω × RowOutcome L n → Mat (n+n)) (a g f : ℝ) :
    totalMass (interiorLaw p A Y V Q L t P a g f) = totalMass p :=
  (edge_total ..).trans (branch_total _ _ (fun _ => experiment_total _))

set_option maxHeartbeats 800000 in
/-- One interior level, including adaptive row probes, adaptive common
column probes, both Bernoulli draws, spectral comparisons and a size test.
The two inverse accuracy statements are only needed on live inputs. -/
theorem interior_step (hd : 0 < d) (hN : n ≤ k*d ∨ nnz A ≤ k*d^2)
    (hY : Y = A ∨ (Y = endpoint A d k ∧ d * sv A k ^ 2 ≤ g*u))
    (p : History Ω) (V : Layer Ω n) (hV : V.Valid p Y (g*u) ℓ f L)
    (Q : Ω → Mat n) (P : Ω × RowOutcome L n → Mat (n+n))
    (hu : 0 < u) (hg : 1 ≤ g) (hl : 1 ≤ ℓ) (ha : a^2 = g*u)
    (ht : 0 < θ)
    (hQ : ∀ h, 0 < p.mass h → Accuracy A (Q h) (g*u) θ)
    (hP : ∀ h : Ω × RowOutcome L n, 0 < p.mass h.1 →
      let B := rowSample A Q a g f L t
      Approx A (B.short A h) u →
      Accuracy (join (B.tall A h) (V.row.tall Y h.1))ᵀ (P h) (g*u) θ)
    (hs : θ^2 * (n+(n+n) : ℕ) ≤ 1/400) (hL : 10 ≤ L) (hn : n+n ≤ 2^L)
    (hf : (1/4)^t ≤ f) (hf' : f ≤ 1)
    (hc : 0 < cap)
    (hbudget : edgeMean n (nnz A) k L (sv A k^2) u g ℓ f ≤ allowance L * cap) :
    let U := interiorLayer A Y V Q L t P a g f
    let W := earlier V L
    ∃ q : History (Inside Ω L n),
      Dominated q (interiorLaw p A Y V Q L t P a g f) ∧
      totalMass p - 5*allowance L ≤ totalMass q ∧ U.Valid q A u g f L ∧
      W.Valid q Y (g*u) ℓ f L ∧
      ∀ w, 0 < q.mass w → 0 < p.mass w.1.1 ∧
        Transfers U W A Y (g*u) w ∧ edgeWork U W A Y w ≤ cap := by
  intro U W
  have hs' : θ^2 * (n+n : ℕ) ≤ 1/400 := by
    exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (by omega : n+n ≤ n+(n+n)))
      (sq_nonneg θ)).trans hs
  obtain ⟨r,hdom,hb,hB⟩ := row_step A p Q hu hg ha ht hQ hs' hL (by omega) hf hf'
  have hr : totalMass p - 2*allowance L ≤ totalMass (branch p r) :=
    branch_loss (mul_nonneg (by norm_num) (allowance_nn _)) hb
  obtain ⟨q,hdom',hm,hU,hW,hgood⟩ := edge_step hd hN hY (branch p r)
    (rowSample A Q a g f L t) (V.lift _) hB (hV.lift r) P hu hg hl ha ht
    (fun h hh => hP h (branch_pos hh).1 (hB.approx h hh)) hs hL hn hf hf' hc hbudget
  refine ⟨q,hdom'.trans (Dominated.branch_mono
    (Dominated.branch_mono (fun _ => le_rfl) hdom) (fun _ _ => le_rfl)),?_,hU,hW,?_⟩
  · linarith only [hr,hm]
  intro w hw
  exact ⟨(branch_pos (branch_pos (hw.trans_le (hdom' w))).1).1,hgood w hw⟩

end KE01.TracePower
