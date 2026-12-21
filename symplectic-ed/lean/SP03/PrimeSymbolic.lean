module
public import SP03.PrimeDenominators

/-! Existence of a Jacobian inverse and coordinate eliminants before
specialization. These statements use the function field of the full datum. -/
@[expose] public section
noncomputable section
namespace SP03.PrimeFiber
open Matrix PrimeLift MvPolynomial
variable {m : ℕ} {K : Type} [Field K]


open Module
def universal (m : ℕ) := generic m ℤ
def dataOver (m : ℕ) := (includeBase m).mapMatrix (universal m)

theorem data_entry (i j : Idx m) : dataOver m i j = dataVar m (i,j) := by
  simp [dataOver,includeBase,universal,generic,dataVar]

theorem agree (m : ℕ) : equations (dataOver m) = symbolicEquations m := by
  have j : (std m (DataField m)).map (C : DataField m →+* Pol m (DataField m)) =
      -Matrix.J (Fin m) (Pol m (DataField m)) := by rw [std,Matrix.map_neg _ (map_neg C),Matrix.map_J]
  have u : constMat (dataOver m) =
      of (fun i j => (C (dataVar m (i,j)) : Pol m (DataField m))) :=
    Matrix.ext fun a b => congrArg C (data_entry a b)
  funext i
  simp only [symbolicEquations,j,equations,eqs,u,generic]

theorem generic_det (m : ℕ) : UnitJac (dataOver m) := by
  have fld : IsField (AlgebraAt (dataOver m)) := by
    unfold AlgebraAt ideal
    rw [agree]
    exact generic_isField m
  obtain ⟨u,a,_,g⟩ := independent_on_open (generic_good m)
  obtain ⟨φ,r⟩ := embed_data a
  have p : φ.mapMatrix (dataOver m)=matrixOf u := Matrix.ext fun i j =>
    (congrArg φ (data_entry i j)).trans (r (i,j))
  obtain ⟨e⟩ := independent_count a
  let x := e.symm ⟨0,(degree_bounds m).1⟩
  have ne : (jac (matrixOf u) x.val).det ≠ 0 := by
    rw [jac_det,← isUnit_iff_ne_zero,← LinearMap.isUnit_iff_isUnit_det,LinearMap.isUnit_iff_ker_eq_bot,
      LinearMap.ker_eq_bot]
    exact (g _ x.property).1.1
  let := fld.toField
  apply isUnit_iff_ne_zero.mpr
  intro v
  have t := Ideal.mem_map_of_mem (MvPolynomial.map φ) (Ideal.Quotient.eq_zero_iff_mem.mp v)
  rw [map_ideal,determinant,RingHom.map_det,jac_map,(change_data φ (dataOver m)).1,(change_data φ (dataOver m)).2,p] at t
  have z : eqs (matrixOf u) x.val = 0 :=
    congrArg matrixOf ((full_zero u (flat x.val)).mpr x.property)
  exact ne ((det_eq x.val (matrixOf u)).symm.trans (mem_zero z t))

def powerRow {R : Type} [CommRing R] (i : Entry m) {n : ℕ} (d : R) (a : Fin n → R) :
    Pol m R := C d * X i ^ n + ∑ j, C (a j) * X i ^ (j.val)

theorem entry_relation (i : Entry m) :
    ∃ n, ∃ a : Fin n → DataField m, powerRow i 1 a ∈ ideal (dataOver m) := by
  let U := dataOver m
  let I := ideal U
  let π := Ideal.Quotient.mkₐ (DataField m) I
  have : Module.Finite (DataField m) (AlgebraAt U) := by
    unfold AlgebraAt U ideal
    rw [agree]
    exact function_field_finite _
  obtain ⟨p,hp,r⟩ := IsIntegral.of_finite (DataField m) (π (X i))
  change Polynomial.aeval (π (X i)) p = 0 at r
  rw [Polynomial.aeval_algHom_apply] at r
  have g : Polynomial.aeval (X i : Pol m (DataField m)) p ∈ I :=
    Ideal.Quotient.eq_zero_iff_mem.mp r
  refine ⟨p.natDegree,fun j => p.coeff j.val,?_⟩
  rw [hp.as_sum] at g
  simp only [map_add,map_pow,map_sum,map_mul,Polynomial.aeval_X,Polynomial.aeval_C] at g
  rw [powerRow,map_one,one_mul]
  rw [← Fin.sum_univ_eq_sum_range] at g
  exact g

end SP03.PrimeFiber
