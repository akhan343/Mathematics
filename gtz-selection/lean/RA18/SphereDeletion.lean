module
public import RA18.SpherePolars
@[expose] public section

/-! A sound score test using only the upper capacity endpoint. -/
open Matrix Finset RA18.NearTetra

namespace RA18.Sphere.Fixed
set_option maxHeartbeats 1600000
set_option linter.style.longLine false

variable {x y z : ℝ} {r : IB} {v : Vec} {t : IT}

lemma domain_ones (h : Domain x y z) : 3 < quad (H x y z) 1 := by
  have hx : 0 < x := by linarith only [h.big]
  have hy := (abs_nonneg z).trans h.third
  have hz := (abs_le.mp h.third).1
  have hp : 0 < 1+x+3*y*z := by
    have h1 : -x ≤ z := (neg_le_neg h.order).trans hz
    have h2 : -(x*x) ≤ y*z := by
      linarith only [mul_le_mul_of_nonneg_left h1 hy,mul_le_mul_of_nonneg_right h.order hx.le]
    linarith only [h2,mul_lt_mul_of_pos_right h.bound hx,h.bound]
  have h3 : 0 < x*(1+x+3*y*z) := mul_pos hx hp
  have h4 : 0 ≤ y+z := by linarith only [hz]
  rw [inverse_H h,quad_ratio,lt_div_iff₀ h.pos]
  simp [quad,form,adj,pt,dotProduct,mulVec,Fin.sum_univ_three,D]
  linarith only [h3,h4,mul_nonneg hx.le h4,sq_nonneg (y+z),sq_nonneg y,sq_nonneg z]

lemma sym_H (h : Domain x y z) : (H x y z)ᵀ=H x y z := by
  rw [inverse_H h,transpose_smul,adj_symm]

lemma Within.cap_upper (h : Within r x y z) (he : defined r=true) :
    Sphere.cap x y z ≤ val (capI r).hi ∧ val (capI r).hi ≤ 3/4 := by
  obtain ⟨hd,hr,_,hu⟩ := of_decide_eq_true he
  have hh : Holds (ratio 3 4) (3/4) := by simpa using hold_ratio 3 4 (by decide)
  exact ⟨(h.cap hd hr).2,(val_le.mpr hu).trans hh.1⟩

lemma Candidate.scoreLow (h : Candidate r t x y z v) (he : defined r=true) :
    val (scoreLow r).lo ≤ Sphere.score v := by
  obtain ⟨hd,_,ht,_⟩ := of_decide_eq_true he
  have hm := h.inverse hd
  have hh : Holds (pairI (inverseI r) (crossI onesV onesV)) (quad (H x y z) 1) :=
    hm.pair (sym_H h.hd) (ones_vec.cross ones_vec)
  have hq := h1.add (ratio_ok (hh.sub h3) (h3.mul (hold_exact (capI r).hi)) ht)
  refine hq.1.trans (le_trans ?_ h.fourth.2.2)
  apply add_le_add le_rfl
  exact div_le_div_of_nonneg_left (sub_nonneg.mpr (domain_ones h.hd).le)
    (by linarith only [h.hd.caps.1])
    (mul_le_mul_of_nonneg_left (h.cap_upper he).1 (by norm_num))

theorem Candidate.nonempty (h : Candidate r t x y z v) (he : defined r=true) :
    nonemptyPatch r t=true := by
  simp only [nonemptyPatch,Bool.and_eq_true,decide_eq_true_eq,all3_iff]
  exact ⟨⟨h.score.interval h.score le_rfl,val_le.mp ((h.scoreLow he).trans h.score.2)⟩,
    fun i j => (h.matrix i j).interval (h.matrix i j) le_rfl⟩

#print axioms Candidate.nonempty
end RA18.Sphere.Fixed
