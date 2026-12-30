import KE01.PowerApply
import KE01.PowerCore

/-! # High-accuracy application of the filtered preconditioner

Both estimates on work hold independently of all sketch success events.
At ratio one the refinement uses an explicit integer degree, so the
algorithm needs no logarithm or square root even to choose this degree. -/

noncomputable section
open Matrix Finset KE01.Recursive KE01.Switch KE01.Power
namespace KE01.PowerApply
open KE01.Stack (Rect)
variable {m d k L r t : ℕ} {C : Rect m d} {R : Pair m r} {Q : Rect m t} {u : ℝ}

theorem degree_one (L : ℕ) : degree 1 L = 51200*L := by
  have h := Refine.rounds_le (show (0:ℝ) < 1/(2*128*1) by norm_num)
    (show (1:ℝ)/(2*128*1) ≤ 2*128 by norm_num)
  have h₁ := (h 8).mpr (by norm_num)
  have h₂ := mt (h 7).mp (by norm_num)
  have he : Refine.rounds (1/(2*128*1)) (2*128) = 8 := by omega
  rw [degree,Refine.degree,he]
  ring

/-- The setup is reused on every call, with a fixed iteration count
for the Chebyshev refinement. -/
def refined (C : Rect m d) (R : Pair m r) (u : ℝ) (L : ℕ) : Work (Code d) :=
  let G := gram C u
  let K := setup C R u L
  let a : ℝ := 1/256
  let b : ℝ := 256
  let count := 51200*L
  ⟨⟨Refine.op G.mat K.val.mat a b count,
    Refine.kernel G.eval K.val.eval a b count,
    (count+1)*(G.cost+K.val.cost+16*d+32)⟩,K.ops⟩

theorem refined_eq (C : Rect m d) (R : Pair m r) (u : ℝ) (L : ℕ) :
    (refined C R u L).val = improve (gram C u) (setup C R u L).val 1 L := by
  unfold improve
  rw [degree_one, show (2:ℝ)*128 = 256 by norm_num, mul_one]
  rfl

theorem refined_work (C : Rect m d) (R : Pair m r) (L : ℕ)
    (hu : 0 < u) (hr : R.Valid) :
    let K := refined C R u L
    K.val.Valid ∧ K.val.cost ≤ (51200*L+1)*(4*nnz C + 18*d + 32 + cap C R L) ∧
    K.ops ≤ r * cap C R L := by
  obtain ⟨hv,_,hc,hops⟩ := setup_spec C R L hu hr
  refine ⟨?_,?_,hops⟩
  · rw [refined_eq]
    exact improve_valid le_rfl (gram_valid _ _) hv L
  · dsimp only [refined,gram]
    exact Nat.mul_le_mul_left _ (by omega)

theorem refined_accurate (hu : 0 < u) (hL : 1 ≤ L) (hr : R.Valid)
    (hq : Qᵀ * Q = 1) (hc : Commute (Q * Qᵀ) (C * Cᵀ))
    (hlow : ∀ x, Qᵀ *ᵥ x = 0 → len2 (Cᵀ *ᵥ x) ≤ 16*u*len2 x)
    (hemb : ∀ x, len2 x / 2 ≤ len2 (R.matᵀ *ᵥ (Q *ᵥ x)))
    (hop : ∀ y, len2 (R.matᵀ *ᵥ y) ≤ 2^(10*L)*len2 y) :
    Accurate (primal C u) (refined C R u L).val.mat (theta L) := by
  let P := preconditioner C (filter C R.mat u L) u
  have ht : P.PosDef ∧ ∀ x, x ⬝ᵥ (P *ᵥ x) ≤ Stack.ridge C u x ∧
      Stack.ridge C u x ≤ 113*(x ⬝ᵥ (P *ᵥ x)) :=
    PowerCore.terminal hu hL hq hc hlow hemb hop
  have hpos := ht.1
  have hK : Accurate P (setup C R u L).val.mat (1/4) := by
    have he : (setup C R u L).val.mat = P⁻¹ := (setup_spec C R L hu hr).2.1
    rw [he]
    refine ⟨(Matrix.isHermitian_iff_isSymm.mp hpos.inv.isHermitian).eq,fun x => ?_⟩
    rw [sub_self, zero_mulVec, dotProduct_zero, abs_zero]
    exact mul_nonneg (by norm_num)
      (by simpa using hpos.inv.posSemidef.dotProduct_mulVec_nonneg x)
  rw [refined_eq]
  refine improve_accurate (G := gram C u) (primal_pos C hu) hpos le_rfl hL hK ?_
  intro x
  have hp : 0 ≤ x ⬝ᵥ (P *ᵥ x) := by
    simpa using hpos.posSemidef.dotProduct_mulVec_nonneg x
  change x ⬝ᵥ (primal C u *ᵥ x) ≤ 128 * (x ⬝ᵥ (P *ᵥ x)) ∧
    x ⬝ᵥ (P *ᵥ x) ≤ 128 * 1 * (x ⬝ᵥ (primal C u *ᵥ x))
  rw [primal_form]
  constructor <;> linarith only [hp, (ht.2 x).1, (ht.2 x).2]

/-- A common factor for application work and construction work per k. -/
def factor (L : ℕ) : ℕ := 10^70 * L^26

private theorem cap_bound (C : Rect m d) (R : Pair m r) (hk : 1 ≤ k) (hL : 1 ≤ L)
    (hr : r ≤ 10^20 * (k+1) * L^8) (hc : R.cost ≤ (L+1)*(2*m+1)) :
    cap C R L ≤ 10^44 * L^17 * (1+m+d+nnz C+k^2) := by
  let M := 1+m+d+nnz C+k^2
  have hM : M ≤ L^16 * M := Nat.le_mul_of_pos_left _ (by positivity)
  have hM' : L * M ≤ L^16 * M := Nat.mul_le_mul_right _ (Nat.le_self_pow (by decide) _)
  have hr' : r^2 ≤ 4*10^40*(L^16*M) := by
    calc
      _ ≤ (10^20 * (2*k) * L^8)^2 := Nat.pow_le_pow_left
        (hr.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega)))) _
      _ = 4*10^40*(L^16*k^2) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by unfold M; omega))
  have hc' : R.cost ≤ 4*(L^16*M) := by
    calc
      _ ≤ (2*L)*(2*M) := hc.trans (Nat.mul_le_mul (by omega) (by unfold M; omega))
      _ = 4*(L*M) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ hM'
  have hsum : nnz C + m + d + R.cost + r^2 + 1 ≤ 10^41*(L^16*M) := by
    have hb : nnz C + m + d + 1 ≤ M := by unfold M; omega
    norm_num at hr' ⊢
    omega
  calc
    _ ≤ 128*(2*L)*(10^41*(L^16*M)) := Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) hsum
    _ = (256*10^41)*L^17*M := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by norm_num))

theorem refined_budget (C : Rect m d) (R : Pair m r)
    (hu : 0 < u) (h : R.Valid) (hk : 1 ≤ k) (hL : 1 ≤ L)
    (hr : r ≤ 10^20 * (k+1) * L^8) (hc : R.cost ≤ (L+1)*(2*m+1)) :
    let K := refined C R u L
    K.val.Valid ∧ K.val.cost ≤ factor L * (1+m+d+nnz C+k^2) ∧
      K.ops ≤ factor L * k * (1+m+d+nnz C+k^2) := by
  obtain ⟨hv,hc',ho⟩ := refined_work C R L hu h
  have hb := cap_bound C R hk hL hr hc
  let M := 1+m+d+nnz C+k^2
  refine ⟨hv,hc'.trans ?_,ho.trans ?_⟩
  · have hsum : 4*nnz C + 18*d + 32 + cap C R L ≤ 10^45*(L^17*M) := by
      have hM : M ≤ L^17*M := Nat.le_mul_of_pos_left _ (by positivity)
      have hh : 4*nnz C + 18*d + 32 ≤ 32*M := by unfold M; omega
      change cap C R L ≤ 10^44 * L^17 * M at hb
      rw [Nat.mul_assoc] at hb
      norm_num at hb ⊢
      omega
    calc
      _ ≤ (10^5*L)*(10^45*(L^17*M)) := Nat.mul_le_mul (by norm_num; omega) hsum
      _ = 10^50*L^18*M := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul (by norm_num)
        (Nat.pow_le_pow_right hL (by decide)))
  · calc
      _ ≤ (10^20 * (2*k) * L^8) * (10^44 * L^17 * M) := Nat.mul_le_mul
        (hr.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega)))) hb
      _ = 2*10^64*L^25*k*M := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul (by norm_num)
        (Nat.pow_le_pow_right hL (by decide))))

end KE01.PowerApply
