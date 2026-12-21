module
public import SP03.TriangleTwist

/-! Signed half-sums and half-differences on the symmetric support. -/
@[expose] public section
noncomputable section
namespace SP03.Triple.Triangle
open Matrix PrimeFiber PrimeLift


namespace Sym
variable {R : Type} [Field R]
def ten {A : Type} (a b c d e f g h i j : A) : Z C → A :=
  Sum.elim (six a b c d e f) (fourTab g h i j)

def cfg : Config B where
  g := 1
  lab _ i := (i,0)
  idx := Prod.fst
  row := ten (.inl 0)
    (.inr (0,(0,0),0)) (.inr (0,(0,0),1)) (.inr (0,(0,0),2))
    (.inr (0,(1,0),0)) (.inr (0,(1,0),1)) (.inr (0,(1,0),2))
    (.inr (1,(0,0),0)) (.inr (1,(0,0),1)) (.inr (1,(0,0),2))
  left _ _ := rfl
  law := by decide
  two := by decide

theorem goodCfg : good cfg.chart := by
  intro i m e
  rcases i with (i|i)|⟨i,j⟩
  · fin_cases i <;> simp [cfg,Config.chart,ten,six,three] at e <;> subst m <;> rfl
  · fin_cases i <;> simp [cfg,Config.chart,ten,six,three] at e <;> subst m <;> rfl
  · rcases bits i with rfl|rfl <;> rcases bits j with rfl|rfl <;>
      simp [cfg,Config.chart,ten,fourTab] at e <;> subst m <;> rfl

theorem on {x} (t : double x 0 0 0) : cfg.on x := by
  intro i a
  rw [t]
  fin_cases i <;> simp [cfg,colors,base,eq_comm]

structure Param (R : Type) where
  u : R
  v : R
  x : R
  y : R
  z : R
  o : R

namespace Param
variable (p : Param R)
def diag : I → R :=
  six (p.o+p.u+p.x) (p.o+p.v+p.y) (p.o+p.z) (p.o+p.u-p.x) (p.o+p.v-p.y) (p.o-p.z)

def factors : Config.Factors B R :=
  fun e _ => three 1 (-(p.y*p.v)/(p.x*p.u)) (p.z*p.v/(p.x*(p.u-p.v))) e

def reg := p.u≠0 ∧ p.v≠0 ∧ p.x≠0 ∧ p.y≠0 ∧ p.z≠0 ∧ p.u-p.v≠0

def fromDiag (d : I → R) : Param R :=
  ⟨(d (.inl 0)+d (.inr 0)-d (.inl 2)-d (.inr 2))/2,
   (d (.inl 1)+d (.inr 1)-d (.inl 2)-d (.inr 2))/2,
   (d (.inl 0)-d (.inr 0))/2,(d (.inl 1)-d (.inr 1))/2,(d (.inl 2)-d (.inr 2))/2,
   (d (.inl 2)+d (.inr 2))/2⟩

theorem back [CharZero R] (d : I → R) : (fromDiag d).diag=d := by
  funext i
  cases i with
  | inl j => fin_cases j <;> simp [diag,six,three,fromDiag] <;> ring
  | inr j => fin_cases j <;> simp [diag,six,three,fromDiag] <;> ring

theorem factor_ne (k : p.reg) (e j) : p.factors e j≠0 := by
  obtain ⟨u,v,x,y,z,d⟩ := k
  fin_cases e <;> simp [factors,three,y,z,v,x,d,u]

end Param

def ex : Param K := ⟨500,983,470,1000,981,40⟩
theorem ex_diag : ex.diag=sample := by funext i; revert i; decide +kernel

structure AtParam (s : Place) (p : Param ℂ) : Prop where
  u : At s p.u ex.u
  v : At s p.v ex.v
  x : At s p.x ex.x
  y : At s p.y ex.y
  z : At s p.z ex.z

theorem repr (s : Place) :
    ∃ p : Param ℂ, p.diag=s.d ∧ AtParam s p ∧ p.reg := by
  let p := Param.fromDiag s.d
  have t : At s 2 2 := by simpa using At.nat s 2
  have q : At s 2⁻¹ 505 := by
    have r := t.inv (by decide)
    rwa [show (2:K)⁻¹=505 from inv_eq_of_mul_eq_one_right (by decide)] at r
  have h : AtParam s p := by
    unfold p Param.fromDiag
    simp only [div_eq_mul_inv]
    constructor
    · exact (((((atD s (.inl 0)).add (atD s (.inr 0))).sub (atD s (.inl 2))).sub (atD s (.inr 2))).mul q)
    · exact (((((atD s (.inl 1)).add (atD s (.inr 1))).sub (atD s (.inl 2))).sub (atD s (.inr 2))).mul q)
    · exact ((atD s (.inl 0)).sub (atD s (.inr 0))).mul q
    · exact ((atD s (.inl 1)).sub (atD s (.inr 1))).mul q
    · exact ((atD s (.inl 2)).sub (atD s (.inr 2))).mul q
  exact ⟨p,Param.back _,h,h.u.ne (by decide),h.v.ne (by decide),h.x.ne (by decide),
    h.y.ne (by decide),h.z.ne (by decide),(h.u.sub h.v).ne (by decide)⟩

end Sym

end SP03.Triple.Triangle
