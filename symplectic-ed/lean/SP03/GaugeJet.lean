module
public import SP03.GaugeEnvelope
public import Mathlib.Algebra.DualNumber

/-! Rigidity over the dual numbers. Differentiating both coefficients
commutes with the Euler derivation of the nilpotent coordinate. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Gauge
open Matrix
variable {m r : ℕ}

open TrivSqZeroExt

abbrev Jet := DualNumber ℂ
def liftC : ℂ →+* Jet := inlHom ℂ ℂ
def eps : Jet →+ Jet where
  toFun x := (0,x.snd)
  map_zero' := rfl
  map_add' _ _ := TrivSqZeroExt.ext (by change (0:ℂ)=0+0; simp) rfl

def prolong (d : Derivation ℚ ℂ ℂ) : Jet →+ Jet where
  toFun x := (d x.fst,d x.snd)
  map_zero' := TrivSqZeroExt.ext (map_zero d) (map_zero d)
  map_add' _ _ := TrivSqZeroExt.ext (map_add d _ _) (map_add d _ _)

theorem eps_rule : Leib eps := by
  intro x y
  apply TrivSqZeroExt.ext
  · change (0:ℂ) = 0*y.fst + x.fst*0
    ring
  · change (x.fst*y.snd+x.snd*y.fst) = (0*y.snd + x.snd*y.fst) + (x.fst*y.snd + x.snd*0)
    ring

theorem prolong_rule (d : Derivation ℚ ℂ ℂ) : Leib (prolong d) := by
  intro x y
  apply TrivSqZeroExt.ext
  · change d (fst (x*y)) = d x.fst*y.fst + x.fst*d y.fst
    rw [fst_mul,Derivation.leibniz,smul_eq_mul,smul_eq_mul]
    ring
  · change d (x.fst*y.snd+x.snd*y.fst) =
      (d x.fst*y.snd+d x.snd*y.fst)+(x.fst*d y.snd+x.snd*d y.fst)
    simp only [map_add,Derivation.leibniz,smul_eq_mul]
    ring

theorem commute (d : Derivation ℚ ℂ ℂ) (x : Jet) :
    prolong d (eps x)=eps (prolong d x) :=
  TrivSqZeroExt.ext (map_zero d) rfl

theorem lifted {ι κ : Type} (M : Matrix ι κ ℂ) : diff eps (M.map liftC)=0 := by
  exact Matrix.ext fun _ _ => rfl

theorem prolonged (d : Derivation ℚ ℂ ℂ) (U : ComplexMat m) :
    diff (prolong d) (U.map liftC)=(md d U).map liftC := by
  apply Matrix.ext
  intro i j
  exact TrivSqZeroExt.ext rfl (map_zero d)

theorem half : liftC (2:ℂ)⁻¹ * 2 = 1 := by
  rw [← map_ofNat liftC 2,← map_mul,inv_mul_cancel₀ (by norm_num),map_one]

theorem skew_J : ((std m ℂ).map liftC)ᵀ= -((std m ℂ).map liftC) := by
  rw [← transpose_map,std_transpose,Matrix.map_neg liftC (map_neg liftC)]

theorem square_J : (std m ℂ).map liftC * (std m ℂ).map liftC = -1 := by
  rw [← Matrix.map_mul,std_square,Matrix.map_neg liftC (map_neg liftC),
    Matrix.map_one liftC (map_zero liftC) (map_one liftC)]

theorem rigid {U : ComplexMat m} (a : AlgebraicIndependent ℚ (flat U)) (E : Thin m r)
    {X Y : Sq r Jet}
    (b : Satisfied (program ((std m ℂ).map liftC) (U.map liftC) (E.map liftC)
      (liftC (2:ℂ)⁻¹) X Y)) : diff eps X=0 ∧ diff eps Y=0 := by
  obtain ⟨A,B,S,T,x,rfl,rfl⟩ := reconstruct half skew_J b
  apply x.fixed_args eps_rule square_J (lifted _) (lifted _) (lifted _)
  apply Matrix.ext
  intro i j
  obtain ⟨d,f⟩ := independent_free a (flat (single i j 1))
  have k : md d U = single i j 1 := Matrix.ext fun i j => f (i,j)
  have t := reciprocity (prolong_rule d) eps_rule (commute d) (lifted U)
    (x.envelope half skew_J (prolong_rule d)
      (by rw [prolonged,md_std,Matrix.map_zero liftC (map_zero liftC)]))
    (x.envelope half skew_J eps_rule (lifted _))
  rw [prolonged,k,map_single,map_one,transpose_single,trace_single_mul,one_smul] at t
  exact t

end SP03.Series.Gauge
end
