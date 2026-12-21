module
public import SP03.Series

/-! Integral series and the order filtration for the no-pole argument. -/
@[expose] public section
noncomputable section
namespace SP03.Series
open HahnSeries

def band (k : ℤ) : AddSubgroup F where
  carrier := {x | ∀ q : ℚ, q < k → x.coeff q = 0}
  zero_mem' := fun _ _ => coeff_zero
  add_mem' := by
    intro x y hx hy q hq
    rw [coeff_add,hx q hq,hy q hq,add_zero]
  neg_mem' := by
    intro x hx q hq
    rw [coeff_neg,hx q hq,neg_zero]

theorem band_iff {k : ℤ} {x : F} : x ∈ band k ↔ ∀ q : ℚ, q < k → x.coeff q = 0 := Iff.rfl

theorem band_prod {i j : ℤ} {x y : F} (hx : x ∈ band i) (hy : y ∈ band j) :
    x*y ∈ band (i+j) := by
  intro q h
  rw [coeff_mul]
  apply Finset.sum_eq_zero
  intro ij hij
  obtain ⟨_,_,eq⟩ := Finset.mem_antidiagonal.mp hij
  rw [← eq,Int.cast_add] at h
  rcases lt_or_ge ij.1 (i:ℚ) with l|l
  · rw [band_iff.mp hx _ l,zero_mul]
  · rw [band_iff.mp hy ij.2 (by linarith),mul_zero]

theorem C_mem (z : ℂ) : (C z : F) ∈ band 0 := by
  intro q l
  rw [Int.cast_zero] at l
  exact coeff_single_of_ne l.ne

theorem p_mem : parameter ∈ band 1 := by
  intro q l
  rw [Int.cast_one] at l
  exact coeff_single_of_ne l.ne

def integral : Subring F where
  toAddSubgroup := band 0
  one_mem' := by simpa using C_mem 1
  mul_mem' := by
    intro x y hx hy
    exact band_prod (i:=0) (j:=0) hx hy

theorem ordered : Pencil.Ordered integral := by
  intro x
  by_cases l : 0 ≤ x.order
  · left
    apply (band_iff (k:=0)).mpr
    intro q h
    rw [Int.cast_zero] at h
    exact coeff_eq_zero_of_lt_order (h.trans_le l)
  have nz : x ≠ 0 := by rintro rfl; simp at l
  have e := order_mul nz (inv_ne_zero nz)
  rw [mul_inv_cancel₀ nz,order_one] at e
  right
  apply (band_iff (k:=0)).mpr
  intro q h
  rw [Int.cast_zero] at h
  apply coeff_eq_zero_of_lt_order
  linarith

theorem diff_band (a : ℂ) (d : Derivation ℚ ℂ ℂ) (k : ℤ) (x : F) (hx : x ∈ band k) :
    differentiate a d x ∈ band k := by
  intro q l
  simp [coeff_diff, band_iff.mp hx _ l]

theorem order_laws : OrderLaws band (differentiate 1 0) 1 where
  monotone := by
    intro i j h x hx q l
    exact band_iff.mp hx q (l.trans_le (by exact_mod_cast h))
  product := band_prod
  twice := by
    intro i x h q l
    rw [two_mul] at h
    have e := band_iff.mp h q l
    rw [coeff_add] at e
    exact add_self_eq_zero.mp e
  index := by simpa using C_mem 1
  euler := by
    intro i x hi hx q l
    have b : q ≠ 0 := (l.trans_le (by exact_mod_cast hi)).ne
    have h := band_iff.mp hx q l
    simpa [coeff_diff,b] using h

theorem finite_order {m : ℕ} (Y : Mat m F) :
    ∃ n : ℕ, entries (band (-(n:ℤ))) Y := by
  obtain ⟨b,hb⟩ := (Set.finite_range (fun i : Idx m × Idx m => (Y i.1 i.2).order)).bddBelow
  obtain ⟨n,en⟩ := exists_nat_gt (-b)
  refine ⟨n,fun i j q l => ?_⟩
  have h : b ≤ (Y i j).order := hb ⟨(i,j),rfl⟩
  apply coeff_eq_zero_of_lt_order
  push_cast at l
  linarith

end SP03.Series
end
