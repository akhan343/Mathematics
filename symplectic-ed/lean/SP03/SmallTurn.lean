module
public import SP03.SmallSimple
public import SP03.Ramification
public import TauCeti.RingTheory.HahnSeries.Twist

/-! Half a turn and simultaneous negation, acting on the price fibers. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Small
open Matrix HahnSeries Ray Function
variable {m : ℕ} {U : ComplexMat m}

def halfChar : Multiplicative ℚ →* ℂˣ where
  toFun q := Units.mk0 (phase (q.toAdd/2)) (Complex.exp_ne_zero _)
  map_one' := Units.ext (by change phase (0/2) = 1; simp [phase])
  map_mul' a b := Units.ext (by
    change phase ((a.toAdd + b.toAdd)/2) = phase (a.toAdd/2) * phase (b.toAdd/2)
    rw [add_div]
    simp [phase,add_mul,Complex.exp_add])

attribute [-instance] HahnSeries.powerSeriesAlgebra in
def half : F ≃+* F := (twistEquiv halfChar).toRingEquiv

theorem half_part (x : F) (q : ℚ) : (half x).coeff q = phase (q/2) * x.coeff q :=
  coeff_twistEquiv halfChar x q

theorem phase_add (p q : ℚ) : phase (p+q)=phase p*phase q := by
  simp [phase,add_mul,Complex.exp_add]

theorem phase_half : phase (1/2) = -1 := by
  rw [phase,show (((1/2:ℚ):ℂ) * (2 * Real.pi * Complex.I))=Real.pi * Complex.I by
    push_cast; ring,Complex.exp_pi_mul_I]

theorem half_parameter : half parameter = -parameter := by
  ext q
  rw [half_part,coeff_neg]
  by_cases h : q=1
  · rw [h,phase_half,neg_one_mul]
  simp [parameter,h]

theorem half_const (z : ℂ) : half (C z)=C z := by
  ext q
  rw [half_part]
  by_cases h : q=0
  · rw [h,zero_div,(phase_one_iff 0).mpr ⟨0,by simp⟩,one_mul]
  simp [HahnSeries.C,h]

theorem half_input (U : ComplexMat m) :
    half.mapMatrix (scale (datum U))= -scale (datum U) := by
  ext i j : 1
  change half (parameter*C (U i j))= -(parameter*C (U i j))
  rw [map_mul,half_parameter,half_const]
  exact _root_.neg_mul parameter (C (U i j))

def move (x : Entire U) : Entire U := by
  have h := minus_critical ((transport half _ _).mp x.property)
  rw [half_input,neg_neg] at h
  exact ⟨_,h⟩

theorem move_coeff (x : Entire U) (i j : Idx m) (q : ℚ) :
    ((move x).val i j).coeff q = phase ((q+1)/2) * (x.val i j).coeff q := by
  change (-half (x.val i j)).coeff q=_
  rw [coeff_neg,half_part,add_div,phase_add,phase_half,mul_neg_one,_root_.neg_mul]

theorem move_price (x : Entire U) : price (move x)=price x := by
  have g (A B : Mat m F) : half (value A B)=value (half.mapMatrix A) (half.mapMatrix B) := by
    simp only [value,pairing,trace,Matrix.diag_apply,Matrix.mul_apply,transpose_apply,Matrix.sub_apply,
      map_sum,map_mul,map_sub]
    rfl
  have h := g (scale (datum U)) x.val
  rw [half_input] at h
  have s := congrArg (fun y : F => y.coeff 0) h
  rw [half_part,zero_div,(phase_one_iff 0).mpr ⟨0,by simp⟩,one_mul] at s
  rw [price,price,s,show (move x).val= -half.mapMatrix x.val from rfl]
  rw [value,value,show -half.mapMatrix x.val - scale (datum U) =
    -(half.mapMatrix x.val - -scale (datum U)) by abel,
    pairing,pairing,transpose_neg,Matrix.neg_mul,Matrix.mul_neg,neg_neg]

theorem move_inj : Injective (move (U:=U)) := by
  intro x y e
  have h : -half.mapMatrix x.val= -half.mapMatrix y.val := congrArg Subtype.val e
  exact Subtype.ext (half.mapMatrix.injective (neg_injective h))

end SP03.Series.Small
end
