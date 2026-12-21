module
public import SP03.Lifting

/-! The initial system at the zero limit and its invertible derivative. -/
@[expose] public section
noncomputable section
namespace SP03.Series
open Matrix HahnSeries
variable {m : ℕ} {X Y : Mat m F} {q : ℚ} {Z U : ComplexMat m}

def scale (X : Mat m F) := parameter • X
theorem scale_sub (X Y : Mat m F) : scale (X-Y) = scale X - scale Y := by
  ext i j : 1
  exact mul_sub parameter (X i j) (Y i j)

theorem low.scale' (x : low q X) : low (q+1) (scale X) := by
  intro i j r l
  change (HahnSeries.single (1:ℚ) (1:ℂ) * X i j).coeff r = 0
  rw [coeff_single_mul,x i j _ (by linarith),mul_zero]

theorem low.scaled (x : low q X) : low q (scale X) :=
  x.scale'.mono (by linarith)
theorem low.drops (x : low q X) : part q (scale X) = 0 :=
  low_iff.mp x.scale' _ (by linarith)

def input (U : ComplexMat m) (X : Mat m F) := datum U - scale X
def form (U : ComplexMat m) (X : Mat m F) :=
  (input U X)ᵀ * X * std m F
def system (U : ComplexMat m) (X : Mat m F) :=
  Xᵀ * std m F * X - std m F + (form U X + (form U X)ᵀ)

theorem input_linear {K : Type} [Field K] {s : K} (n : s ≠ 0) (V B : Mat m K) :
    critical (s⁻¹ • V) B ↔ linearCrit (V - s • B) B := by
  have e : V - s • B = s • (s⁻¹ • V - B) := by rw [smul_sub,smul_inv_smul₀ n]
  rw [e]
  simp only [linearCrit,critical,pairing,transpose_smul,Matrix.smul_mul,trace_smul,
    smul_eq_mul,mul_eq_zero,n,false_or]

theorem system_iff (U : ComplexMat m) (X : Mat m F) :
    system U X = 0 ↔ critical (rescaled U) X := by
  obtain ⟨f⟩ := complex_model
  rw [rescaled,input_linear nonzero]
  have e : linearCrit (datum U - parameter • X) X ↔ critical (X + input U X) X := by
    simp only [critical,linearCrit,add_sub_cancel_left]
    rfl
  rw [e,transport f,map_add]
  have g : critical (f.mapMatrix X + f.mapMatrix (input U X)) (f.mapMatrix X) ↔
      linearCrit (f.mapMatrix (input U X)) (f.mapMatrix X) := by
    simp [critical,linearCrit]
  have j : f.mapMatrix (std m F) = std m ℂ := by
    ext i k
    rcases i with i|i <;> rcases k with k|k <;>
      simp [std_blocks,Matrix.one_apply,apply_ite f]
  have tr (A : Mat m F) : f.mapMatrix Aᵀ = (f.mapMatrix A)ᵀ := rfl
  rw [g,← linear_system_iff,← f.mapMatrix.injective.eq_iff (a:=system U X)]
  simp only [system,form,linearSystem,gram,symPart,map_add,map_sub,map_zero,map_mul,tr,j]

theorem low.input' (x : low 0 X) (U : ComplexMat m) : over U (input U X) :=
  ⟨(datum_low _).sub x.scaled,by rw [input,part_sub,part_data,x.drops,sub_zero]⟩

theorem center_eq (x : over Z X) (c : linearCrit U Z) : over 0 (system U X) := by
  obtain ⟨a,b⟩ := x.1.input' U
  have d : low 0 (form U X) := (a.tr.right x.1).right jlow
  refine ⟨((x.1.tr.right jlow |>.right x.1).sub jlow).add (d.add d.tr),?_⟩
  have k : part 0 (form U X) = Uᵀ * Z * std m ℂ := by
    rw [form,right_part (a.tr.right x.1) jlow,right_part a.tr x.1,jpart,part_transpose,b,x.2]
  rw [system,part_add,part_sub,right_part (x.1.tr.right jlow) x.1,right_part x.1.tr jlow,
    jpart,part_transpose,x.2,part_add,part_transpose,k]
  exact (linear_system_iff _ _).mpr c

theorem leading_system (x : over Z X) (y : over Z Y) (b : low q (X-Y)) :
    part q (system U X - system U Y) = linearJac U Z (part q (X-Y)) := by
  obtain ⟨a,l⟩ := x.1.input' U
  have e : input U X - input U Y = 0 - scale (X-Y) := by rw [input,input,scale_sub]; abel
  have d : low q (input U X - input U Y) := by
    rw [e,low_iff]
    intro r t
    rw [part_sub,part_zero,low_iff.mp b.scaled _ t,sub_zero]
  have diff : form U X - form U Y =
      (input U X)ᵀ * (X-Y) * std m F + (input U X - input U Y)ᵀ * Y * std m F := by
    simp only [form,transpose_sub,Matrix.mul_sub,Matrix.sub_mul]; abel
  have initial : part q (form U X - form U Y) = Uᵀ * part q (X-Y) * std m ℂ := by
    rw [diff,part_add,right_part (a.tr.left b) jlow,left_part a.tr b,
      right_part (d.tr.right y.1) jlow,right_part d.tr y.1,part_transpose,l,part_transpose,e,
      part_sub q 0,b.drops,part_zero,jpart]
    simp
  have full : system U X - system U Y =
      (X-Y)ᵀ * std m F * X + Yᵀ * std m F * (X-Y) +
      ((form U X - form U Y) + (form U X - form U Y)ᵀ) := by
    simp only [system,transpose_sub,Matrix.sub_mul,Matrix.mul_sub]; abel
  rw [full,part_add,part_add,right_part (b.tr.right jlow) x.1,right_part b.tr jlow,
    left_part (y.1.tr.right jlow) b,right_part y.1.tr jlow,jpart,x.2,part_transpose,
    part_transpose,y.2,part_add,part_transpose,initial]
  rfl

theorem unique_lift (a : AlgebraicIndependent ℚ (flat U)) (c : linearCrit U Z) :
    ∃! X : Mat m F, over Z X ∧ critical (rescaled U) X := by
  have h : SimpleAt (system U) Z (linearJac U Z) :=
    ⟨fun _ x => center_eq x c, fun _ _ x y _ _ b => leading_system (U:=U) x y b,
      linear_free (u:=flat U) (X:=Z) (independent_free a) c⟩
  simpa only [system_iff] using h.lift

end SP03.Series
end
