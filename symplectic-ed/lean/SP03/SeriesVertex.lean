module
public import SP03.LeadingSystem

/-! Specialization to zero in the full critical fiber of the Hahn field. -/
@[expose] public section
noncomputable section
namespace SP03.Series
open Matrix HahnSeries
variable {m : ℕ} {X : Mat m F} {U : ComplexMat m}

theorem nonneg {x : F} (h : x ∈ integral) : ∀ q < 0, x.coeff q = 0 :=
  fun q l => band_iff.mp (show x ∈ band 0 from h) q (by simpa)

def reduction : integral →+* ℂ where
  toFun x := x.val.coeff 0
  map_zero' := rfl
  map_one' := by change (1:F).coeff 0 = 1; simp
  map_add' x y := coeff_add
  map_mul' x y := by
    exact (coeff_product (nonneg x.property) (nonneg y.property)
      (show (0:ℚ) ≤ 0+0 by simp)).trans (ite_eq_left (by simp))

theorem test : Pencil.UnitTest integral reduction := by
  intro x non
  have nz : x.val ≠ 0 := HahnSeries.ne_zero_of_coeff_ne_zero
    (show x.val.coeff 0 ≠ 0 from non)
  have e := order_mul nz (inv_ne_zero nz)
  rw [mul_inv_cancel₀ nz,order_one] at e
  have le : x.val.order ≤ 0 := order_le_of_coeff_ne_zero
    (show x.val.coeff 0 ≠ 0 from non)
  apply (band_iff (k:=0)).mpr
  intro r h
  rw [Int.cast_zero] at h
  exact coeff_eq_zero_of_lt_order (by linarith)

theorem integral_represent (x : low 0 X) :
    ∃ A : Mat m integral, A.map integral.subtype = X ∧ A.map reduction = part 0 X := by
  let A : Mat m integral := of fun i j => ⟨X i j,show X i j ∈ band 0 from
    band_iff.mpr (fun q l => x i j q (by simpa using l))⟩
  exact ⟨A,rfl,rfl⟩

def limit (X : Mat m F) := part 0 (scale X)
def Branches (U : ComplexMat m) := {X // critical (rescaled U) X}
def AtZero (U : ComplexMat m) := {X // critical (rescaled U) X ∧ limit X = 0}

theorem integral_scale (a : AlgebraicIndependent ℚ (flat U)) (c : critical (rescaled U) X) :
    low 0 (scale X) := no_escape a c

theorem reduce_zero (a : AlgebraicIndependent ℚ (flat U)) (s : Pencil.Split U)
    (c : critical (rescaled U) X) (z : limit X = 0) :
    low 0 X ∧ linearCrit U (part 0 X) := by
  have l : low 0 (input U X) := (datum_low U).sub (integral_scale a c)
  obtain ⟨A,h,k⟩ := integral_represent l
  have r : A.map reduction = U := by
    rw [k,input,part_sub,part_data,show part 0 (scale X) = _ from z,sub_zero]
  have g : linearCrit (A.map integral.subtype) X := by
    rw [h]
    exact (input_linear nonzero (datum U) X).mp c
  obtain ⟨Y,e,b⟩ := Pencil.linear_specialize integral ordered reduction test A (r.symm ▸ s) g
  rw [← e]
  rw [r] at b
  exact ⟨fun i j => nonneg (Y i j).property,b⟩

theorem zero_equiv (a : AlgebraicIndependent ℚ (flat U)) (s : Pencil.Split U) :
    Nonempty (AtZero U ≃ {Z // linearCrit U Z}) := by
  let f : AtZero U → {Z // linearCrit U Z} :=
    fun X => ⟨part 0 X.val,(reduce_zero a s X.property.1 X.property.2).2⟩
  have inj : Function.Injective f := by
    intro X Y eq
    have d : part 0 X.val = part 0 Y.val := congrArg Subtype.val eq
    obtain ⟨x,h⟩ := reduce_zero a s X.property.1 X.property.2
    have y := (reduce_zero a s Y.property.1 Y.property.2).1
    apply Subtype.ext
    exact (unique_lift a h).unique ⟨⟨x,rfl⟩,X.property.1⟩ ⟨⟨y,d.symm⟩,Y.property.1⟩
  have sur : Function.Surjective f := by
    rintro ⟨Z,c⟩
    obtain ⟨X,⟨x,b⟩,_⟩ := unique_lift a c
    exact ⟨⟨X,b,x.1.drops⟩,Subtype.ext x.2⟩
  exact ⟨Equiv.ofBijective f ⟨inj,sur⟩⟩

theorem zero_count (a : AlgebraicIndependent ℚ (flat U)) (s : Pencil.Split U) :
    Nonempty (AtZero U ≃ Fin (2^m)) := by
  obtain ⟨e⟩ := zero_equiv a s
  obtain ⟨b⟩ := Pencil.count_of_split s
  exact ⟨e.trans b⟩

end SP03.Series
end
