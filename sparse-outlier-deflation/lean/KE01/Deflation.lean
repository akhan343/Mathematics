import KE01.Dual
import KE01.Layers
import KE01.Woodbury

noncomputable section
open Matrix Finset
namespace KE01
variable {n l : ℕ}

theorem quasi_triangle (x y : Vec n) :
    len2 x ≤ 2 * len2 y + 2 * len2 (x-y) := by
  rw [len2_sum, len2_sum, len2_sum, Finset.mul_sum, Finset.mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [Pi.sub_apply]
  nlinarith [sq_nonneg (x i - 2 * y i)]

theorem len2_sub_comm (x y : Vec n) : len2 (x - y) = len2 (y - x) := by
  simp only [len2_sum, Pi.sub_apply]
  apply sum_congr rfl
  intros
  ring

def ridge (L : Mat n) (β : ℝ) := β • (1 : Mat n) + Lᵀ * L

theorem ridge_quad (L : Mat n) (β : ℝ) (x : Vec n) :
    x ⬝ᵥ (ridge L β *ᵥ x) = β * len2 x + len2 (L *ᵥ x) := by
  simp only [ridge, add_mulVec, smul_mulVec, one_mulVec, dotProduct_add, dotProduct_smul,
    smul_eq_mul, ← mulVec_mulVec, dotProduct_transpose_mulVec, len2]

theorem perturb {A L : Mat n} {β : ℝ}
    (he : ∀ x, len2 ((A - L) *ᵥ x) ≤ β * len2 x) (x : Vec n) :
    len2 (A *ᵥ x) ≤ 2 * (x ⬝ᵥ (ridge L β *ᵥ x)) ∧
    x ⬝ᵥ (ridge L β *ᵥ x) ≤ 2 * len2 (A *ᵥ x) + 3 * β * len2 x := by
  have h := he x
  rw [sub_mulVec] at h
  have hu := quasi_triangle (L *ᵥ x) (A *ᵥ x)
  rw [len2_sub_comm] at hu
  rw [ridge_quad]
  constructor <;> linarith [quasi_triangle (A *ᵥ x) (L *ᵥ x)]

def quality (l d : ℕ) (κ : ℝ) := 2 + 6 * (l:ℝ)^2 * d * κ^2

namespace Plan
variable (p : Plan n l) (A : Mat n) (d k : ℕ) {κ : ℝ}

def precond := ridge (p.approx A d k) (p.shift A d k)

theorem sandwich (h : p.Valid A d) (htail : sv A k ≤ κ * sv A (n-1)) (x : Vec n) :
    len2 (A *ᵥ x) ≤ 2 * (x ⬝ᵥ (p.precond A d k *ᵥ x)) ∧
    x ⬝ᵥ (p.precond A d k *ᵥ x) ≤ quality l d κ * len2 (A *ᵥ x) := by
  obtain ⟨hl,hu⟩ := perturb (p.error A d k h) x
  refine ⟨hl, hu.trans ?_⟩
  have hb := (p.shift_bound A d k h).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sv_nn _ _) htail 2) (by positivity))
  have hs := mul_le_mul_of_nonneg_right hb (len2_nonneg x)
  have ha := mul_le_mul_of_nonneg_left (min_bound A x)
    (show 0 ≤ 6 * (l:ℝ)^2 * d * κ^2 by positivity)
  unfold quality
  linarith only [hs,ha]

theorem packing (h : p.Valid A d) :
    ∃ (F : Matrix (Fin n) (Fin (p.width A d k)) ℝ)
      (G : Matrix (Fin (p.width A d k)) (Fin n) ℝ),
    p.approx A d k = F * G ∧ (∀ a, rowWidth F a ≤ l * max 1 d) ∧
      (∀ a, rowWidth Gᵀ a ≤ l * max 1 d) :=
  layers_factor_sparse (p.block A) (p.chosen A d k) p.flip h.2

theorem pos_shift (hA : IsUnit A.det) (h : p.Valid A d)
    (hr : p.width A d k < n) : 0 < p.shift A d k := by
  by_contra! ha
  have hz := le_antisymm ha (p.shift_nonneg A d k)
  have he : A = p.approx A d k := by
    apply ext_of_mulVec_single
    intro j
    have hm := p.error A d k h (Pi.single j 1)
    rw [hz, zero_mul, sub_mulVec] at hm
    exact sub_eq_zero.mp (dotProduct_self_eq_zero.mp (le_antisymm hm (len2_nonneg _)))
  obtain ⟨F,G,hfg,-⟩ := p.packing A d k h
  have hl := (rank_mul_le_left F G).trans (rank_le_card_width F)
  rw [← hfg, ← he, rank_of_isUnit A ((isUnit_iff_isUnit_det _).mpr hA),
    Fintype.card_fin, Fintype.card_fin] at hl
  exact hr.not_ge hl

end Plan
end KE01
