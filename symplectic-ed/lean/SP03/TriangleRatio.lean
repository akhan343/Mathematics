module
public import SP03.TriangleCanonical

/-! Product ratios in the symmetric chart. -/
@[expose] public section
noncomputable section
namespace SP03.Triple.Triangle
open Matrix PrimeFiber PrimeLift


namespace Sym
variable {s : Place} {p : Param ℂ} {X : ComplexMat 3}
def exampleC : Config.Factors B K := fun e _ => three 1 949 923 e
def exampleData := cfg.data sample exampleC

theorem fits (h : p.diag=s.d) (v : AtParam s p) :
    Fits s (cfg.data p.diag p.factors) exampleData := by
  rw [h]
  apply Config.fits
  · intro e i
    have a := ((v.y.mul v.v).neg).mul ((v.x.mul v.u).inv (by decide))
    have b := (v.z.mul v.v).mul ((v.x.mul (v.u.sub v.v)).inv (by decide))
    have j : -(ex.y*ex.v)*(ex.x*ex.u)⁻¹=949 := by
      rw [← div_eq_mul_inv,div_eq_iff (by decide)]; decide
    have w : ex.z*ex.v*(ex.x*(ex.u-ex.v))⁻¹=923 := by
      rw [← div_eq_mul_inv,div_eq_iff (by decide)]; decide
    rw [j,← div_eq_mul_inv] at a
    rw [w,← div_eq_mul_inv] at b
    fin_cases e; exact At.one _; exact a; exact b
  · decide

def prod2 (x : Xs ℂ) (i : E) := x i (0,0)*x i (1,0)

theorem cross_zero {d : D} (k : AlgebraicIndependent ℚ d) (h : critical (diagonal d) X)
    (t : cfg.on (coord d X)) (i : E) :
    mixR d (r i) 0 0*prod2 (coord d X) (r i)+mixL d (l i) 0 0*prod2 (coord d X) (l i)=0 := by
  have z (e) : coord d X e (0,1)=0 := by
    by_contra g; exact (by exact (by decide : ((0,0) : C) ≠ (0,1)) : cfg.lab e (cfg.idx (0,1))≠(0,1)) ((t _ _).mp g)
  have u := congrFun (mixed_eq k h 0) i
  rw [mixed_apply,sum_bit] at u
  simpa only [alt,prod2,zero_add,z,zero_mul,mul_zero,add_zero,Pi.zero_apply] using u

theorem rule (k : AlgebraicIndependent ℚ p.diag) (w : p.reg)
    (h : critical (diagonal p.diag) X) (t : cfg.on (coord p.diag X)) :
    cfg.rule (coord p.diag X) p.factors := by
  have v := cross_zero k h t 2
  have u := cross_zero k h t 1
  let x := coord p.diag X
  change mixR p.diag 1 0 0*prod2 x 1+mixL p.diag 0 0 0*prod2 x 0=0 at v
  change mixR p.diag 0 0 0*prod2 x 0+mixL p.diag 2 0 0*prod2 x 2=0 at u
  simp [mixR,mixL,coeff,Param.diag,six,three,ix,l,r,bb,show (1:E)+1=2 by decide,
    show (1:E)+2=0 by decide,show (2:E)+1=0 by decide,show (2:E)+2=1 by decide] at v u
  have k1 : p.x*p.u≠0 := mul_ne_zero w.2.2.1 w.1
  have k2 : p.x*(p.u-p.v)≠0 := mul_ne_zero w.2.2.1 w.2.2.2.2.2
  have g (e) : prod2 x e=p.factors e 0*prod2 x 0 := by
    fin_cases e
    · exact (one_mul _).symm
    · change prod2 x 1= -(p.y*p.v)/(p.x*p.u)*prod2 x 0
      rw [div_mul_eq_mul_div,eq_div_iff k1]
      linear_combination v/4
    · change prod2 x 2= p.z*p.v/(p.x*(p.u-p.v))*prod2 x 0
      rw [div_mul_eq_mul_div,eq_div_iff k2]
      linear_combination u/4
  intro e i
  rcases bits i with rfl|rfl
  · exact g e
  · rw [mul_comm]; exact g e

end Sym

end SP03.Triple.Triangle
