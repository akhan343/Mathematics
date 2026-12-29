module
public import FR11.RotationMixed
public import FR11.FanParity
public import FR11.GeneralSmall

/-! # Highest terms of a nilpotent infinitesimal symmetry -/
@[expose] public section
noncomputable section
namespace FR11.Rotation
open Module Fan
variable {m : ℕ} {A : Family ℝ 7 m} {T : Module.End ℝ (Vec 7)} {S : Module.End ℝ (Vec m)}

theorem leibniz (h : Equivariant A T S) (x y : Vec 7) (n : ℕ) :
    (S^n) (B A x y) = ∑ i ∈ Finset.range (n+1),
      (n.choose i : ℝ) • B A ((T^i) x) ((T^(n-i)) y) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',mul_apply_eq_comp,ih,map_sum]
    simp only [map_smul,h _ _,smul_add,Finset.sum_add_distrib]
    rw [Finset.sum_range_succ' (fun i => ((n+1).choose i : ℝ) •
      B A ((T^i) x) ((T^(n+1-i)) y))]
    simp only [Nat.choose_zero_right,Nat.cast_one,one_smul,Nat.sub_zero,
      Nat.choose_succ_succ,Nat.cast_add,add_smul,Finset.sum_add_distrib]
    rw [Finset.sum_range_succ' (fun i => (n.choose i : ℝ) •
      B A ((T^i) x) (T ((T^(n-i)) y)))]
    rw [Finset.sum_range_succ (fun i => (n.choose (i+1) : ℝ) •
      B A ((T^(i+1)) x) ((T^(n+1-(i+1))) y))]
    simp only [Nat.choose_zero_right,Nat.choose_succ_self,Nat.cast_zero,
      Nat.cast_one,one_smul,zero_smul,add_zero,Nat.sub_zero,Nat.add_sub_add_right,
      pow_succ' T,mul_apply_eq_comp]
    rw [add_assoc,add_right_inj,add_left_inj]
    refine Finset.sum_congr rfl fun i hi => ?_
    have := Finset.mem_range.mp hi
    rw [show n-i = n-(i+1)+1 by omega,pow_succ',mul_apply_eq_comp]

theorem kill {r i : ℕ} (h : T^(r+1) = 0) (hi : r < i) : T^i = 0 := by
  obtain ⟨t,hte⟩ := Nat.exists_eq_add_of_le (show r+1 ≤ i from hi)
  rw [hte,pow_add,h,zero_mul]

theorem leading (h : Equivariant A T S) {r : ℕ} (ht : T^(r+1) = 0) (x y : Vec 7) :
    (S^(r+r)) (B A x y) = ((r+r).choose r : ℝ) • B A ((T^r) x) ((T^r) y) := by
  rw [leibniz h,Finset.sum_eq_single_of_mem r (Finset.mem_range.mpr (by omega))]
  · rw [Nat.add_sub_cancel]
  · intro i _ hi
    rcases lt_or_gt_of_ne hi with h'|h'
    · simp [kill ht (show r < r+r-i by omega)]
    · simp [kill ht h']

theorem second_kills (h : Equivariant A T S) {r : ℕ} (ht : T^(r+1) = 0)
    {x y : Vec 7} (hx : x ∈ (T^r).ker) (hy : y ∈ (T^r).ker) :
    (S^(r+r-1)) (B A x y) = 0 := by
  rw [leibniz h]
  rw [LinearMap.mem_ker] at hx hy
  apply Finset.sum_eq_zero
  intro i _
  rcases lt_trichotomy i r with hi|hi|hi
  · rcases (show r ≤ r+r-1-i by omega).eq_or_lt with he|he
    · simp [← he,hy]
    · simp [kill ht he]
  · simp [hi,hx]
  · simp [kill ht hi]

end FR11.Rotation
