module

public import MF31.AffineMedian
public import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-! # A triangle inequality for support functions of principal inverses -/
@[expose] public section
namespace MF31
open Matrix Finset
noncomputable section
variable {n : ℕ}
local notation "V" => Fin n → ℝ
local notation "M" => Matrix (Fin n) (Fin n) ℝ

namespace Principal

def value (A : M) (r p : V) (J : Finset (Fin n)) : ℝ :=
  (fun i : J => r i) ⬝ᵥ ((A.submatrix (fun i : J => i.val) (fun i : J => i.val))⁻¹ *ᵥ
    (fun i : J => p i))

def support (A : M) (r p : V) : ℝ :=
  univ.sup' univ_nonempty (value A r p)

theorem le_support (A : M) (r p : V) (J : Finset (Fin n)) : value A r p J ≤ support A r p :=
  le_sup' (value A r p) (mem_univ J)

theorem support_nonneg (A : M) (r p : V) : 0 ≤ support A r p := by
  simpa [value,dotProduct] using le_support A r p ∅

private theorem det_update {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (ha : 0 < A.det) (r p : ι → ℝ) (t : ℝ) :
    (A - t • vecMulVec p r).det = A.det * (1 - t * (r ⬝ᵥ (A⁻¹ *ᵥ p))) := by
  have hu : IsUnit A.det := isUnit_iff_ne_zero.mpr ha.ne'
  have he : A - t • vecMulVec p r = A + replicateCol Unit ((-t) • p) * replicateRow Unit r := by
    ext i j
    simp [Matrix.mul_apply,sub_eq_add_neg,vecMulVec,mul_assoc]
  rw [he,det_add_replicateCol_mul_replicateRow hu,det_unique (n:=Unit),Matrix.add_apply,
      Matrix.one_apply_eq,Matrix.mul_mul_apply]
  change A.det * (1 + (r ⬝ᵥ (A⁻¹ *ᵥ ((-t) • p)))) = _
  rw [Matrix.mulVec_smul,dotProduct_smul]
  simp [sub_eq_add_neg]

theorem perturb (A : M) (h : IsP A) (r p : V) {t : ℝ} (ht : support A r p < t) :
    IsP (A - t⁻¹ • vecMulVec p r) := by
  have hp := (support_nonneg A r p).trans_lt ht
  intro J hj
  have ha := h J hj
  rw [principalMinor_def] at ha ⊢
  let f : J → Fin n := Subtype.val
  change 0 < (A.submatrix f f - t⁻¹ • vecMulVec (p ∘ f) (r ∘ f)).det
  rw [det_update _ ha]
  exact mul_pos ha (sub_pos.mpr ((inv_mul_lt_iff₀ hp).mpr
    (by rw [mul_one]; exact (le_support A r p J).trans_lt ht)))

theorem bound (A : M) (h : IsP A) (r p x : V) (he : ∀ i, x i * (A *ᵥ x - p) i ≤ 0) :
    r ⬝ᵥ x ≤ support A r p := by
  by_contra! hx
  have hp := (support_nonneg A r p).trans_lt hx
  have hn : x ≠ 0 := by intro hh; simp [hh] at hp
  obtain ⟨i,hi⟩ := (perturb A h r p hx).sign x hn
  have hs : vecMulVec p r *ᵥ x = (r ⬝ᵥ x) • p := by
    ext i
    simp [mulVec,dotProduct,vecMulVec,Finset.sum_mul]
    exact sum_congr rfl fun _ _ => by ring
  rw [Matrix.sub_mulVec,Matrix.smul_mulVec,hs,inv_smul_smul₀ hp.ne'] at hi
  exact hi.not_ge (he i)


theorem triangle (A B : M) (ha : IsP A) (hb : IsP B) (hc : IsP (B*A)) (r s p q : V) :
    s ⬝ᵥ p ≤ support A (-r) p + support B (-s) q + support (B*A) (r + s ᵥ* A) (B *ᵥ p + q) := by
  obtain ⟨x,he⟩ := median_path A B ha p q
  let y := A *ᵥ x - p
  have h₁ := bound A ha (-r) p x fun i => (he i).1
  have h₂ := bound B hb (-s) q y fun i => (he i).2.1
  have h₃ := bound (B*A) hc (r + s ᵥ* A) (B *ᵥ p + q) x (by
    intro i
    simpa only [Matrix.mulVec_sub,Matrix.mulVec_mulVec,sub_sub] using (he i).2.2)
  rw [neg_dotProduct] at h₁
  rw [show y = A *ᵥ x - p from rfl,neg_dotProduct,dotProduct_sub,dotProduct_mulVec] at h₂
  rw [add_dotProduct] at h₃
  linarith

theorem square (A : M) (h : IsP2 A) (r s p q : V) :
    s ⬝ᵥ p ≤ support A (-r) p + support A (-s) q + support (A*A) (r + s ᵥ* A) (A *ᵥ p + q) :=
  triangle A A h.1 h.1 h.2 r s p q


theorem achieved (A : M) (r p : V) : ∃ J, support A r p = value A r p J := by
  obtain ⟨J,_,he⟩ := Finset.exists_mem_eq_sup'
    Finset.univ_nonempty (value A r p)
  exact ⟨J,he⟩

/-- An obstruction to a strict leading-coefficient test at a directed cycle. -/
theorem cycle (A : M) (h : IsP2 A) (r s p q : V) (a b : ℝ)
    (ha : ∀ J, a ≤ value A r p J) (hb : ∀ J, b ≤ value A s q J) :
    ∃ J, a+b+s ⬝ᵥ p ≤ value (A*A) (r + s ᵥ* A) (A *ᵥ p + q) J := by
  have ht := square A h r s p q
  obtain ⟨J,hJ⟩ := achieved A (-r) p
  obtain ⟨K,hK⟩ := achieved A (-s) q
  obtain ⟨L,hL⟩ := achieved (A*A) (r + s ᵥ* A) (A *ᵥ p + q)
  have neg (w y : V) (S : Finset (Fin n)) : value A (-w) y S = -value A w y S := by
    unfold value
    rw [← neg_dotProduct]
    rfl
  rw [hJ,hK,hL,neg,neg] at ht
  exact ⟨L,by linarith [ha J,hb K]⟩

end Principal
end
end MF31

#print axioms MF31.Principal.square
#print axioms MF31.Principal.cycle

