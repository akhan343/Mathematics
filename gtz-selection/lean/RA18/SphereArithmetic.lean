module
public import RA18.SphereFixed
@[expose] public section

/-! Soundness of dyadic products, reciprocals, squares and roots. -/
open Matrix Finset RA18.NearTetra

namespace RA18.Sphere.Fixed
set_option maxHeartbeats 1600000
set_option linter.style.longLine false

variable {u v w : I} {a b c : ℝ} {m n : ℤ}

lemma Holds.interp {l r : ℝ} (ha : l ≤ a) (hb : a ≤ r) (h1 : Holds u (l*b))
    (h2 : Holds u (r*b)) : Holds u (a*b) := by
  rcases le_total 0 b with h|h
  · exact ⟨h1.1.trans (mul_le_mul_of_nonneg_right ha h),
      (mul_le_mul_of_nonneg_right hb h).trans h2.2⟩
  exact ⟨h2.1.trans (mul_le_mul_of_nonpos_right hb h),
    (mul_le_mul_of_nonpos_right ha h).trans h1.2⟩

lemma Holds.mul (h : Holds u a) (g : Holds v b) : Holds (u*v) (a*b) := by
  let L := min (min (u.lo*v.lo) (u.lo*v.hi)) (min (u.hi*v.lo) (u.hi*v.hi))
  let R := max (max (u.lo*v.lo) (u.lo*v.hi)) (max (u.hi*v.lo) (u.hi*v.hi))
  have corner (x y : ℤ) (hl : L ≤ x*y) (hr : x*y ≤ R) :
      Holds (u*v) (val x*val y) :=
    ⟨(val_le.mpr (down_mono hl)).trans (down_bound x y),
      (up_bound x y).trans (val_le.mpr (up_mono hr))⟩
  have h00 := corner u.lo v.lo ((min_le_left _ _).trans (min_le_left _ _))
    ((le_max_left _ _).trans (le_max_left _ _))
  have h01 := corner u.lo v.hi ((min_le_left _ _).trans (min_le_right _ _))
    ((le_max_right _ _).trans (le_max_left _ _))
  have h10 := corner u.hi v.lo ((min_le_right _ _).trans (min_le_left _ _))
    ((le_max_left _ _).trans (le_max_right _ _))
  have h11 := corner u.hi v.hi ((min_le_right _ _).trans (min_le_right _ _))
    ((le_max_right _ _).trans (le_max_right _ _))
  apply Holds.interp h.1 h.2 <;> rw [mul_comm] <;> apply Holds.interp g.1 g.2 <;>
    rw [mul_comm] <;> assumption

lemma Holds.mag (h : Holds u a) : |a| ≤ val (mag u) := by
  rw [Fixed.mag,val_max,val_neg]
  exact abs_le.mpr ⟨by rw [neg_le]; exact (neg_le_neg h.1).trans (le_max_left _ _),
    h.2.trans (le_max_right _ _)⟩

lemma Holds.square (h : Holds u a) : Holds (square u) (a^2) := by
  let d := max 0 (max u.lo (-u.hi))
  have hl : val d ≤ |a| := by
    simp only [d,val_max,val_zero,val_neg]
    exact max_le (abs_nonneg _) (max_le (h.1.trans (le_abs_self _))
      ((neg_le_neg h.2).trans (neg_le_abs _)))
  have hd : 0 ≤ val d := val_nn.mpr (le_max_left _ _)
  rw [← sq_abs,pow_two]
  exact ⟨(down_bound d d).trans (mul_self_le_mul_self hd hl),
    (mul_self_le_mul_self (abs_nonneg _) h.mag).trans (up_bound _ _)⟩

lemma Holds.inv (h : Holds u a) (hu : 0 < u.lo) : Holds (invI u) a⁻¹ := by
  have ha : 0 < a := (val_pos.mpr hu).trans_le h.1
  have hb := val_pos.mp (ha.trans_le h.2)
  have hi : 0 < val u.lo := val_pos.mpr hu
  constructor
  · apply le_trans _ (one_div_le_one_div_of_le ha h.2 |>.trans_eq (one_div a))
    rw [one_div,val,val,inv_div,div_le_div_iff₀ QR (by exact_mod_cast hb)]
    simpa [invI] using round_down (Q*Q) u.hi hb
  · apply le_trans ((one_div a).symm.le.trans (one_div_le_one_div_of_le hi h.1))
    rw [one_div,val,val,inv_div,div_le_div_iff₀ (by exact_mod_cast hu) QR]
    simpa [invI] using round_up (Q*Q) u.lo hu


lemma root_bounds (z : ℤ) (hz : 0 ≤ z) :
    val (lowerRoot z)^2 ≤ val z ∧ val z ≤ val (lowerRoot z+1)^2 := by
  let k := (z*Q).toNat
  have he : (k:ℤ)=z*Q := Int.toNat_of_nonneg (mul_nonneg hz QZ.le)
  have hl : lowerRoot z*lowerRoot z ≤ z*Q := by
    rw [← he]
    exact (show (k.sqrt:ℤ)*k.sqrt ≤ k by exact_mod_cast Nat.sqrt_le k)
  have hh : z*Q ≤ (lowerRoot z+1)*(lowerRoot z+1) := by
    rw [← he]
    exact (show (k:ℤ) ≤ ((k.sqrt:ℤ)+1)*(k.sqrt+1) by exact_mod_cast (Nat.lt_succ_sqrt k).le)
  have hl' : (lowerRoot z:ℝ)*lowerRoot z ≤ (z:ℝ)*Q := by exact_mod_cast hl
  have hh' : (z:ℝ)*Q ≤ ((lowerRoot z+1:ℤ):ℝ)*((lowerRoot z+1:ℤ):ℝ) := by exact_mod_cast hh
  have heq (a : ℤ) : val a^2 = (((a:ℝ)*a)/Q)/Q := by rw [pow_two,val,div_mul_div_comm,div_div]
  rw [heq,heq,val,div_le_div_iff_of_pos_right QR,div_le_div_iff_of_pos_right QR,
    div_le_iff₀ QR,le_div_iff₀ QR]
  exact ⟨hl',hh'⟩

lemma Holds.sqrt (h : Holds u a) (hl : 0 ≤ u.lo) : Holds (sqrtI u) (Real.sqrt a) := by
  have ha : 0 ≤ a := (val_nn.mpr hl).trans h.1
  have hh := val_nn.mp (ha.trans h.2)
  have hr := Real.sq_sqrt ha
  have hj := Real.sqrt_nonneg a
  have hu : 0 ≤ val (lowerRoot u.hi+1) := val_nn.mpr (by unfold lowerRoot; omega)
  change val (lowerRoot u.lo) ≤ _ ∧ _ ≤ val (lowerRoot u.hi+1)
  exact ⟨by nlinarith only [hr,hj,(root_bounds u.lo hl).1.trans h.1],
    by nlinarith only [hr,hu,h.2.trans (root_bounds u.hi hh).2]⟩

#print axioms Holds.mul
#print axioms Holds.square
#print axioms Holds.inv
#print axioms Holds.sqrt
end RA18.Sphere.Fixed
