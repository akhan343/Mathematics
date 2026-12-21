module
public import SP03.FlowPoleUnit
public import SP03.FlowArcEnds

/-! Substitution and lifting in the bivariate ring ℂ[s,y], t=s^12. -/
@[expose] public section
noncomputable section
namespace SP03.Series.DiagPhase.FlowPole
open Matrix DiagonalLoss
set_option maxHeartbeats 2400000
attribute [local instance 2000] HahnSeries.instAlgebra

abbrev Bi := MvPolynomial Bool ℂ
abbrev Table := Mat 4 Bi
abbrev Data := Mat 4 (Polynomial ℂ)

def path (P : Data) : HF :=
  of fun i j => Polynomial.aeval parameter (P i j)

namespace Bi
def r : Bi := MvPolynomial.X false
def v : Bi := MvPolynomial.X true

def ev (y : F) : Bi →+* F :=
  MvPolynomial.eval₂Hom HahnSeries.C (fun b => if b then y else root)

def index : I := .inl 0
def into (b : Bool) : Var := if b then some (.inr (index,index)) else none
def embed : Bi →ₐ[ℂ] Poly := MvPolynomial.rename into

theorem ev_x (y : F) (b : Bool) :
    ev y (MvPolynomial.X b) = if b then y else root := MvPolynomial.eval₂Hom_X' _ _ _

theorem ev_r (y : F) : ev y r = root := ev_x y false
theorem ev_v (y : F) : ev y v = y := ev_x y true

theorem via (Y : HF) (P : Bi) :
    plug 0 Y (embed P) = ev (Y index index) P := by
  induction P using MvPolynomial.induction_on with
  | C c => simp [plug,embed,ev]
  | add _ _ h k => rw [map_add,map_add,h,k,map_add]
  | mul_X _ b h =>
    rw [map_mul,map_mul,h,map_mul,ev_x,embed,MvPolynomial.rename_X]
    have u := MvPolynomial.eval₂Hom_X' HahnSeries.C (read 0 Y) (into b)
    rw [show plug 0 Y (MvPolynomial.X (into b)) = read 0 Y (into b) from u]
    cases b <;> rfl

theorem solve (P : Bi) : ∃ y : F, Lower 0 y ∧ y=root * ev y P := by
  obtain ⟨Y,⟨k,h⟩,_⟩ := correction (zero_low 0) (of fun _ _ => embed P)
  refine ⟨Y index index,k.1 _ _,?_⟩
  rw [← via]
  exact congrArg (fun Z : HF => Z index index) h

variable {y : F}
theorem bounded (h : Lower 0 y) (P : Bi) : Lower 0 (ev y P) := by
  let Y : HF := of fun _ _ => y
  have l : low 0 Y := fun _ _ => h
  rw [← show Y index index = y from rfl,← via]
  exact poly_low (zero_low 0) l _

theorem shift (h : Lower 0 y) (P : Bi) : Lower (1/12) (root * ev y P) := by
  simpa only [add_zero] using root_order.mul (bounded h P)

def base : Polynomial ℂ →ₐ[ℂ] Bi := Polynomial.aeval (r^12)

theorem ev_base (y : F) (p : Polynomial ℂ) : ev y (base p) = Polynomial.aeval parameter p := by
  induction p using Polynomial.induction_on' with
  | add p q a b => rw [map_add,map_add,a,b,map_add]
  | monomial n x =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial,base,map_mul,map_pow,Polynomial.aeval_X,
      Polynomial.aeval_C,map_mul,map_pow,map_pow,ev_r,map_mul,map_pow,Polynomial.aeval_C,Polynomial.aeval_X]
    have f : root^12 = parameter := by
      rw [root_pow,show ((12:ℕ):ℚ)/12=1 by norm_num]
      rfl
    rw [f]
    change ev y (MvPolynomial.C x) * _ = _
    rw [ev,MvPolynomial.eval₂Hom_C]
    rfl

def arc (P : Data) : Table := of fun i j => base (P i j)
def cnst (L : M) : Table := (MvPolynomial.C : ℂ →+* Bi).mapMatrix L

theorem ev_arc (y : F) (P : Data) : (ev y).mapMatrix (arc P) = path P := by
  ext i j : 1
  exact ev_base _ _

theorem ev_cnst (y : F) (L : M) : (ev y).mapMatrix (cnst L) = datum L := by
  ext i j : 1
  change ev y (MvPolynomial.C (L i j)) = _
  rw [ev,MvPolynomial.eval₂Hom_C]
  rfl

theorem ev_smul (y : F) (p : Bi) (N : Table) :
    (ev y).mapMatrix (p • N) = ev y p • (ev y).mapMatrix N := by
  ext i j : 1
  exact map_mul (ev y) p (N i j)

theorem numerator (h : Lower 0 y) (L : M) (N : Table) :
    over L ((ev y).mapMatrix (cnst L + r • N)) := by
  rw [map_add,ev_cnst,ev_smul,ev_r]
  have v : low (1/12) (root • (ev y).mapMatrix N) := fun i j => shift h _
  exact ⟨(datum_low L).add (v.mono (by norm_num)),
    by rw [part_add,part_data,low_iff.mp v _ (by norm_num),add_zero]⟩

end Bi
end SP03.Series.DiagPhase.FlowPole
end
