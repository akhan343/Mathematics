module
public import SP03.TriangleRatio

/-! A polynomial witness for the homogeneous symmetric system. -/
@[expose] public section
noncomputable section
namespace SP03.Triple.Triangle
open Matrix PrimeFiber PrimeLift


namespace Sym
variable {R : Type} [Field R]
def head (p : Param R) :=
  let u := p.u; let v := p.v; let x := p.x; let y := p.y; let z := p.z
  2*v*(-2*u^2*v*x-u^2*y^2+u^2*z^2+2*u*v^2*x+2*u*v*x^2-2*u*v*z^2-v^2*x^2+v^2*z^2)

def direction (p : Param R) : Z C → R :=
  let u := p.u; let v := p.v; let x := p.x; let y := p.y; let z := p.z
  ten (head p)
    (-2*u*(-2*u^2*v*y+u^2*y^2-u^2*z^2+2*u*v^2*y-2*u*v*y^2+2*u*v*z^2+v^2*x^2-v^2*z^2))
    (-2*(u-v)*(2*u^2*v*z-u^2*y^2+u^2*z^2-2*u*v^2*z+v^2*x^2-v^2*z^2))
    (2*v*(2*u^2*v*x-u^2*y^2+u^2*z^2-2*u*v^2*x+2*u*v*x^2-2*u*v*z^2-v^2*x^2+v^2*z^2))
    (-2*u*(2*u^2*v*y+u^2*y^2-u^2*z^2-2*u*v^2*y-2*u*v*y^2+2*u*v*z^2+v^2*x^2-v^2*z^2))
    (-2*(u-v)*(-2*u^2*v*z-u^2*y^2+u^2*z^2+2*u*v^2*z+v^2*x^2-v^2*z^2))
    (-(v/x)*(-u*y-u*z+v*x+v*z)^2)
    (-(v/x)*(u*y+u*z+v*x-v*z)^2)
    (-(v/x)*(u*y-u*z+v*x+v*z)^2)
    (v/x*(-u*y+u*z+v*x-v*z)^2)

variable {s : Place} {p : Param ℂ}
theorem head_ne (h : AtParam s p) : firstKey (direction p) ≠ 0 := by
  have t : At s 2 2 := by simpa using At.nat s 2
  have a : At s (head p) (head ex) := by
    unfold head
    dsimp only
    repeat' first | exact t | exact h.u | exact h.v | exact h.x | exact h.y | exact h.z |
      apply At.add | apply At.sub | apply At.neg | apply At.mul | apply At.pow
  exact a.ne (by decide +kernel)

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 8000 in
theorem linear_direction (w : p.reg) :
    linSys cfg.chart (cfg.data p.diag p.factors) (direction p) 0 := by
  have x := w.2.2.1
  have u := w.1
  have plus (a b c d : B) : ((a,b)+(c,d) : C)=(a+c,b+d) := rfl
  intro i
  have h : ∀ i : Z C, i=.inl (.inl 0) ∨ i=.inl (.inl 1) ∨ i=.inl (.inl 2) ∨
    i=.inl (.inr 0) ∨ i=.inl (.inr 1) ∨ i=.inl (.inr 2) ∨
    i=.inr (0,0) ∨ i=.inr (0,1) ∨ i=.inr (1,0) ∨ i=.inr (1,1) := by decide
  rcases h i with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · trivial
  all_goals
    simp [cfg,Config.chart,Config.data,Config.which,line,front,lin,coeff,coupling,
      other,sum_col,plus,Param.factors,Param.diag,ix,direction,head,ten,six,three,
      fourTab,l,r,bb,show (1:E)+1=2 by decide,show (1:E)+2=0 by decide]
  all_goals field_simp
  all_goals ring

end Sym

end SP03.Triple.Triangle
