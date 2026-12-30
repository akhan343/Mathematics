import KE01.ChainScale

/-! # A typed history of the adaptive trial

Every level gets its own fresh row and column bits. The matrices used by
the probes are functions of the prefix and, for the column probes, also
of the new row outcome. The success predicate is for analysis only.
It records actual compact matrix comparisons and the sparsity tests. -/

noncomputable section
open Matrix Finset
namespace KE01.TracePower
open KE01.Stack
variable {Ω : Type} [Fintype Ω] {n i j : ℕ}

def endSlots (U : Layer Ω n) (Y : Mat n) (h : Ω) : ℕ :=
  1 + selected (U.row.z h) + selected (U.col.z h) + nnz (U.core Y h) + selected (U.col.z h)^2

def edgeSlots (U V : Layer Ω n) (A Y : Mat n) (h : Ω) : ℕ :=
  1 + selected (U.row.z h) + selected (V.row.z h) +
    2 * selected (U.col.z h) + nnz (U.core A h) + nnz (packedCore V.row U.col Y h)

omit [Fintype Ω] in
theorem edgeSlots_cast (U V : Layer Ω n) (A Y : Mat n) (h : Ω) :
    (edgeSlots U V A Y h : ℝ) = edgeWork U V A Y h := by
  unfold edgeSlots edgeWork
  push_cast
  rfl

omit [Fintype Ω] in
theorem terminal_slots {U : Layer Ω n} {h : Ω} {k L : ℕ} (Y : Mat n)
    (hs : SizeOk U h (finalCap k L)) :
    Schedule.TerminalCap L k (endSlots U Y h) := by
  have hsize {m d : ℕ} (X : Rect m d) : nnz X ≤ m*d := by
    calc
      _ ≤ ∑ _i : Fin m, d := sum_le_sum fun i _ => by
        simpa only [Fintype.card_fin,rowWidth] using card_le_univ (univ.filter fun j => X i j ≠ 0)
      _ = _ := by simp
  obtain ⟨hr,hc⟩ := hs
  unfold finalCap at hr hc
  exact ⟨selected (U.row.z h),selected (U.col.z h),nnz (U.core Y h),rfl,
    hsize (U.core Y h),by unfold Schedule.capScale; exact_mod_cast hr,
    by unfold Schedule.capScale; exact_mod_cast hc⟩

def Layer.Point (U : Layer Ω n) (Y : Mat n) (u : ℝ) (w : Ω) : Prop :=
  Approx Y (U.row.short Y w) u ∧ Approx (U.row.short Y w)ᵀ (U.core Y w)ᵀ u

theorem Layer.Valid.point {U : Layer Ω n} {Y : Mat n} {u g f : ℝ} {L : ℕ}
    {p : History Ω} (h : U.Valid p Y u g f L) (w : Ω) (hw : 0 < p.mass w) :
    U.Point Y u w := ⟨h.rows.approx w hw,h.dual w hw⟩

namespace Trial
variable (D : Trial n)

structure Tape (Ω : Type) [Fintype Ω] where
  law : History Ω
  pass : Ω → Prop

structure Stage (Ω : Type) [Fintype Ω] (n : ℕ) extends Tape Ω where
  U : Layer Ω n
  slots : Ω → ℕ → ℕ

def seed : Tape Unit where
  law := ⟨fun _ => 1,fun _ => zero_le_one,by simp⟩
  pass _ := True

def shift (i j : ℕ) := if i < D.T then D.v i else D.up j

theorem zero_shift (i : ℕ) (hi : i ≤ D.T) : D.shift i 0 = D.v i := by
  rw [shift]
  split
  · rfl
  next h =>
    rw [show i = D.T by omega]
    exact D.start_shift

def Suffix (w : ℕ → ℕ) (i : ℕ) : Prop :=
  (∀ r, i ≤ r → r < D.T → w r * Schedule.rhoN D.B D.R r ≤
    Schedule.capScale D.L * D.B^(4*r+6) *
      (nnz D.A + Schedule.rhoN D.B D.R r * D.k^2)) ∧
  Schedule.TerminalCap D.L D.k (w D.T)

theorem suffix_cons {w : ℕ → ℕ} (hw : D.Suffix w (i+1)) (z : ℕ)
    (hz : (z:ℝ) ≤ D.cap i) (hi : i < D.T) :
    D.Suffix (fun r => if r = i then z else w r) i := by
  constructor
  · intro r hir hr
    by_cases he : r = i
    · subst r
      simp only [↓reduceIte]
      have hp := D.rho_pos i
      rw [cap,insideCap,← mul_le_mul_iff_of_pos_right hp] at hz
      rw [mul_assoc,add_mul,div_mul_cancel₀ _ hp.ne',mul_comm ((D.k:ℝ)^2)] at hz
      unfold Schedule.capScale
      unfold ρ at hz
      exact_mod_cast hz
    · simp only [ite_eq_right he]
      exact hw.1 r (by omega) hr
  · simp only [ite_eq_right hi.ne']
    exact hw.2

structure Alive (p : Tape Ω) (loss : ℕ) : Prop where
  full : totalMass p.law = 1
  live : ∃ q : History Ω, Dominated q p.law ∧ 1 - loss*allowance D.L ≤ totalMass q ∧
    ∀ w, 0 < q.mass w → p.pass w

structure Certified (p : Stage Ω n) (i j loss : ℕ) : Prop where
  full : totalMass p.law = 1
  slots : ∀ w, p.pass w → D.Suffix (p.slots w) i
  live : ∃ q : History Ω, Dominated q p.law ∧ 1 - loss*allowance D.L ≤ totalMass q ∧
    p.U.Valid q (D.X i) (D.shift i j) (D.γ i) (tiny n) D.L ∧
    ∀ w, 0 < q.mass w → p.pass w

theorem seed_alive : D.Alive seed 0 := by
  have h : totalMass seed.law = 1 := by simp [totalMass,History.avg,seed]
  exact ⟨h,seed.law,fun _ => le_rfl,by simp [h],fun _ _ => trivial⟩

theorem Certified.alive {D : Trial n} {p : Stage Ω n} {loss : ℕ}
    (h : D.Certified p i j loss) : D.Alive p.toTape loss := by
  obtain ⟨q,hd,hm,_,hp⟩ := h.live
  exact ⟨h.full,q,hd,hm,hp⟩

structure EndInput (Ω : Type) where
  Q : Ω → Mat n
  P : Ω × RowOutcome D.L n → Mat n

structure InnerInput (Ω : Type) where
  Q : Ω → Mat n
  P : Ω × RowOutcome D.L n → Mat (n+n)

def endRoot (j : ℕ) : ℝ := Real.sqrt (4*D.up j)
def innerRoot (i : ℕ) : ℝ := Real.sqrt (D.γ i * D.v i)

theorem endRoot_sq (j) : D.endRoot j ^2 = 4*D.up j :=
  Real.sq_sqrt (mul_nonneg (by norm_num) (D.up_pos j).le)

theorem innerRoot_sq (i) : D.innerRoot i ^2 = D.γ i * D.v i :=
  Real.sq_sqrt (mul_nonneg (zero_le_one.trans (D.ge_one _)) (D.shift_pos i).le)

def EndReady (p : Tape Ω) (j : ℕ) (z : D.EndInput Ω) : Prop :=
  let Y := D.X D.T
  let R := rowSample Y z.Q (D.endRoot j) 4 (tiny n) D.L (5*D.L)
  (∀ h, p.pass h → Accuracy Y (z.Q h) (4*D.up j) D.θ) ∧
  (∀ h : Ω × RowOutcome D.L n, p.pass h.1 → Approx Y (R.short Y h) (D.up j) →
    Accuracy (R.tall Y h)ᵀ (z.P h) (4*D.up j) D.θ)

def InnerReady (p : Stage Ω n) (i : ℕ) (z : D.InnerInput Ω) : Prop :=
  let Y := D.X (i+1)
  let R := rowSample D.A z.Q (D.innerRoot i) (D.γ i) (tiny n) D.L (5*D.L)
  (∀ h, p.pass h → Accuracy D.A (z.Q h) (D.γ i * D.v i) D.θ) ∧
  (∀ h : Ω × RowOutcome D.L n, p.pass h.1 → Approx D.A (R.short D.A h) (D.v i) →
    Accuracy (join (R.tall D.A h) (p.U.row.tall Y h.1))ᵀ (z.P h) (D.γ i * D.v i) D.θ)

def terminal (p : Tape Ω) (j : ℕ) (z : D.EndInput Ω) : Stage (Ends Ω D.L n) n :=
  let Y := D.X D.T
  let U := endLayer Y z.Q D.L (5*D.L) z.P (D.endRoot j) (tiny n)
  { law := endLaw p.law Y z.Q D.L (5*D.L) z.P (D.endRoot j) (tiny n)
    pass := fun w => p.pass w.1.1 ∧ U.Point Y (D.up j) w ∧ SizeOk U w (finalCap D.k D.L)
    U := U
    slots := fun w _ => endSlots U Y w }

def inner (p : Stage Ω n) (i : ℕ) (z : D.InnerInput Ω) : Stage (Inside Ω D.L n) n :=
  let Y := D.X (i+1)
  let U := interiorLayer D.A Y p.U z.Q D.L (5*D.L) z.P (D.innerRoot i) (D.γ i) (tiny n)
  let W := earlier p.U D.L
  { law := interiorLaw p.law D.A Y p.U z.Q D.L (5*D.L) z.P (D.innerRoot i) (D.γ i) (tiny n)
    pass := fun w => p.pass w.1.1 ∧ U.Point D.A (D.v i) w ∧
      Transfers U W D.A Y (D.v (i+1)) w ∧ edgeWork U W D.A Y w ≤ D.cap i
    U := U
    slots := fun w r => if r = i then edgeSlots U W D.A Y w else p.slots w.1.1 r }

theorem add_loss {b c : ℝ} {r s : ℕ}
    (hr : 1 - r*allowance D.L ≤ b) (hs : b - s*allowance D.L ≤ c) :
    1 - (↑(r+s:ℕ))*allowance D.L ≤ c := by
  push_cast
  linarith only [hr,hs]

end Trial
end KE01.TracePower
