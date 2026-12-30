import KE01.Select

noncomputable section
open Matrix Finset
namespace KE01
variable {n l : ℕ}

structure Plan (n l : ℕ) where
  rows : Fin l → Finset (Fin n)
  cols : Fin l → Finset (Fin n)
  flip : Fin l → Bool

def orient (b : Bool) (A : Mat n) := if b then Aᵀ else A

namespace Plan
variable (p : Plan n l) (A : Mat n) (d k : ℕ)

def block (i : Fin l) : Mat n :=
  orient (p.flip i) (restrictRows (restrictRows A (p.rows i))ᵀ (p.cols i))ᵀ

def Valid : Prop :=
  A = ∑ i, orient (p.flip i) (p.block A i) ∧ ∀ i, Thin (p.block A i) d

theorem block_sv (i : Fin l) : sv (p.block A i) k ≤ sv A k := by
  have ht (X : Mat n) : sv (orient (p.flip i) X) k = sv X k := by
    unfold orient
    split
    · exact sv_trans _ _
    · rfl
  rw [block, ht, sv_trans]
  refine (sv_restrict _ _ _).trans ?_
  rw [sv_trans]
  exact sv_restrict _ _ _

def chosen (i : Fin l) := keep (p.block A i) (2*d*k)
def small (i : Fin l) := remainder (p.block A i) (2*d*k)
def width : ℕ := ∑ i, (p.chosen A d k i).card
def approx : Mat n :=
  ∑ i, orient (p.flip i) (restrictRows (p.block A i) (p.chosen A d k i))
def shift : ℝ := (l : ℝ) * d * ∑ i, peak (p.small A d k i)

theorem width_bound : p.width A d k ≤ l * (2*d*k) := by
  simpa [width, chosen] using sum_le_sum (s := (univ : Finset (Fin l)))
    (fun i _ => keep_card (p.block A i) (2*d*k))

theorem shift_nonneg : 0 ≤ p.shift A d k :=
  mul_nonneg (by positivity) (sum_nonneg fun _ _ => peak_nn _)

theorem shift_bound (h : p.Valid A d) :
    p.shift A d k ≤ 2 * (l : ℝ) ^ 2 * d * sv A k ^ 2 := by
  have hb (i : Fin l) : peak (p.small A d k i) ≤ 2 * sv A k ^ 2 := by
    refine peak_le (by positivity) fun j => (rem_bound (k := k) (h.2 i) j).trans ?_
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (sv_nn _ _) (p.block_sv A k i) 2) (by norm_num)
  unfold shift
  refine (mul_le_mul_of_nonneg_left (sum_le_sum (fun i _ => hb i)) (by positivity)).trans ?_
  rw [sum_const, card_fin, nsmul_eq_mul]
  nlinarith

theorem decompose (h : p.Valid A d) :
    A - p.approx A d k = ∑ i, orient (p.flip i) (p.small A d k i) := by
  conv_lhs => lhs; rw [h.1]
  rw [approx, ← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  simp only [chosen, small, ← retained]
  unfold orient
  split <;> simp

private theorem sum_len (f : Fin l → Vec n) :
    len2 (∑ i, f i) ≤ (l : ℝ) * ∑ i, len2 (f i) := by
  simp only [len2_sum, Finset.sum_apply]
  rw [sum_comm (f := fun i j => (f i j) ^ 2), Finset.mul_sum]
  refine sum_le_sum fun j _ => ?_
  simpa only [one_mul, one_pow, sum_const, card_fin, nsmul_eq_mul, mul_one] using
    sum_mul_sq_le_sq_mul_sq univ (fun _ : Fin l => (1:ℝ)) (fun i => f i j)

theorem error (h : p.Valid A d) (x : Vec n) :
    len2 ((A - p.approx A d k) *ᵥ x) ≤ p.shift A d k * len2 x := by
  rw [p.decompose A d k h, sum_mulVec]
  refine (sum_len _).trans ?_
  rw [shift, mul_assoc, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [Finset.sum_mul, Finset.mul_sum]
  refine sum_le_sum fun i _ => ?_
  have hb : ∀ y, len2 (p.small A d k i *ᵥ y) ≤
      d * peak (p.small A d k i) * len2 y :=
    thin_bound (rem_thin (h.2 i) _) (peak_nn _) (peak_ge _)
  rw [← mul_assoc]
  unfold orient
  split
  · exact transpose_bound hb x
  · exact hb x

end Plan
end KE01
