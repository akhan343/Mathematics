module
public import SP03.JetTraceAffine

/-! The first three coefficients of an integral unramified Hahn series. -/
@[expose] public section
noncomputable section
namespace SP03.Series.JetFrame
open Matrix JetFrame
set_option maxHeartbeats 3500000

open Jet HahnSeries

structure Tri (x : F) (a b c : ℂ) : Prop where
  over : OverCoeff a x
  fixed : turn x=x
  one : x.coeff 1=b
  two : x.coeff 2=c

namespace Tri
variable {x y : F} {a b c d e f : ℂ}

theorem const (a : ℂ) : Tri (DiagPole.cst a) a 0 0 := by
  change Tri (single 0 a) a 0 0
  refine ⟨⟨fun r h => by simp [h.ne],by simp⟩,?_,by simp,by simp⟩
  ext r
  rw [turn_coeff]
  by_cases z : r=0
  · simp [z,phase]
  simp [z]

theorem param : Tri parameter 0 1 0 :=
  ⟨⟨fun r h => by simp [parameter,show r≠1 by linarith],by simp [parameter]⟩,
    turn_s,by simp [parameter],by simp [parameter]⟩

theorem add (h : Tri x a b c) (l : Tri y d e f) : Tri (x+y) (a+d) (b+e) (c+f) :=
  ⟨h.over.add l.over,by rw [map_add,h.fixed,l.fixed],
    by rw [coeff_add,h.one,l.one],by rw [coeff_add,h.two,l.two]⟩

theorem neg (h : Tri x a b c) : Tri (-x) (-a) (-b) (-c) :=
  ⟨h.over.neg,by rw [map_neg,h.fixed],by rw [coeff_neg,h.one],by rw [coeff_neg,h.two]⟩

theorem sub (h : Tri x a b c) (l : Tri y d e f) : Tri (x-y) (a-d) (b-e) (c-f) :=
  by simpa only [sub_eq_add_neg] using h.add l.neg

theorem mul (h : Tri x a b c) (l : Tri y d e f) :
    Tri (x*y) (a*d) (b*d+a*e) (c*d+b*e+a*f) := by
  refine ⟨h.over.mul l.over,by rw [map_mul,h.fixed,l.fixed],?_,?_⟩
  · rw [product_diff h.over h.fixed l.over l.fixed,h.one,l.one]
  have q := coeff_product (coeff_diff_zero h.over h.fixed) (coeff_diff_zero l.over l.fixed)
    (show (2:ℚ) ≤ 1+1 by norm_num)
  simp only [mul_sub,sub_mul,coeff_sub,coeff_mul_single,coeff_single_mul,sub_zero,h.one,l.one,
    h.two,l.two] at q
  norm_num at q
  linear_combination q

theorem div (h : Tri x a b c) (l : Tri y d e f) (hd : d≠0) :
    Tri (x/y) (a/d) ((b-a/d*e)/d) ((c-((b-a/d*e)/d)*e-a/d*f)/d) := by
  have o : OverCoeff (a/d) (x/y) := by
    rw [div_eq_mul_inv,div_eq_mul_inv]
    exact h.over.mul (l.over.inv hd)
  have r : Tri (x/y) (a/d) ((x/y).coeff 1) ((x/y).coeff 2) :=
    ⟨o,by rw [map_div₀,h.fixed,l.fixed],rfl,rfl⟩
  have m := r.mul l
  rw [div_mul_cancel₀ _ (l.over.ne hd)] at m
  have w : (x/y).coeff 1=(b-a/d*e)/d := by
    apply (eq_div_iff hd).mpr
    linear_combination h.one - m.one
  refine ⟨o,r.fixed,w,?_⟩
  rw [← w,eq_div_iff hd]
  linear_combination h.two - m.two
end Tri

#print axioms Tri.div

end SP03.Series.JetFrame
end
