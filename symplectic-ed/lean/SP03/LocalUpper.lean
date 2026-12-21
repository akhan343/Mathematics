module
public import SP03.Multiplier

/-! Distinct lifts have distinct leading multipliers. -/
@[expose] public section
noncomputable section
namespace SP03.Series
open Matrix
variable {m : ℕ} {U Z : ComplexMat m} {X Y : Mat m F} {q : ℚ}

theorem other_skew {L : Type} [Field L] [CharZero L] {s : L} {V W : Mat m L} (ne : s ≠ 0)
    (c : critical (s⁻¹ • V) W) :
    skew ((V - s • W) * (s • W)ᵀ * std m L) := by
  have t := (polynomial_system.mp (transpose_branch c)).2
  rw [residual,← transpose_sub,transpose_transpose] at t
  have e : s • (s⁻¹ • V-W) = V-s • W := by
    rw [smul_sub,smul_inv_smul₀ ne]
  rw [← e,transpose_smul,Matrix.smul_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.smul_mul,
    skew,transpose_smul,transpose_smul,show (_ * Wᵀ * _)ᵀ = _ from t,smul_neg,smul_neg]

theorem diff_left (x : over Z (scale X)) (y : over Z (scale Y))
    (c : critical (rescaled U) X) (b : critical (rescaled U) Y)
    (d : low q (scale X - scale Y)) : skew (((U-Z)*(part q (scale X-scale Y))ᵀ -
      part q (scale X-scale Y)*Zᵀ) * std m ℂ) := by
  have s : skew ((input U X * (scale X)ᵀ - input U Y * (scale Y)ᵀ) * std m F) := by
    have l : skew (input U X * (scale X)ᵀ * std m F) := other_skew nonzero (V:=datum U) c
    have r : skew (input U Y * (scale Y)ᵀ * std m F) := other_skew nonzero (V:=datum U) b
    unfold skew at *
    rw [Matrix.sub_mul,transpose_sub,l,r]; abel
  have k : input U X * (scale X)ᵀ - input U Y * (scale Y)ᵀ =
      input U X * (scale X-scale Y)ᵀ - (scale X-scale Y) * (scale Y)ᵀ := by
    simp only [input,transpose_sub,Matrix.mul_sub,Matrix.sub_mul]
    abel
  rw [k] at s
  have l := x.input0 U
  have t := (l.1.left d.tr).sub (d.right y.1.tr)
  have f := congrArg (part q) s
  rw [part_transpose,part_neg,right_part t jlow,part_sub,left_part l.1 d.tr,right_part d y.1.tr,
    part_transpose,part_transpose,l.2,y.2,jpart] at f
  exact f

theorem diff_right (x : over Z (scale X)) (y : over Z (scale Y))
    (c : critical (rescaled U) X) (b : critical (rescaled U) Y)
    (d : low q (scale X - scale Y)) (l : low q (multiplier U X - multiplier U Y)) :
    (U-Z)ᵀ * part q (scale X-scale Y) = (part q (scale X-scale Y))ᵀ * Z := by
  have k : (input U X)ᵀ * (scale X-scale Y) - (scale X-scale Y)ᵀ * scale Y =
      std m F * scale (multiplier U X - multiplier U Y) * std m F := by
    rw [scale_sub,Matrix.mul_sub (std m F),Matrix.sub_mul,← (multi_rel c).2.2.2,← (multi_rel b).2.2.2]
    simp only [input,transpose_sub,Matrix.mul_sub,Matrix.sub_mul]
    abel
  have h := x.input0 U
  have f := congrArg (part q) k
  rw [part_sub,left_part h.1.tr d,right_part d.tr y.1,part_transpose,part_transpose,h.2,y.2,
    right_part (jlow.left l.scaled) jlow,left_part jlow l.scaled,l.drops,mul_zero,zero_mul,sub_eq_zero] at f
  exact f

theorem separates (a : AlgebraicIndependent ℚ (flat U)) (z : CentreOne U)
    (x y : Above U z.val)
    (e : part 0 (multiplier U x.val) = part 0 (multiplier U y.val)) : x = y := by
  have h : over z.val (scale x.val) := ⟨integral_scale a x.property.1,x.property.2⟩
  have k : over z.val (scale y.val) := ⟨integral_scale a y.property.1,y.property.2⟩
  have n : z.val ≠ 0 := fun l => by simpa [l] using z.property.2
  have r := ((central_small z.property.2).mp z.property.1).2
  by_contra ne
  obtain ⟨q,d,t⟩ := leading (show scale x.val - scale y.val ≠ 0 from fun b =>
    ne (Subtype.ext (smul_right_injective _ nonzero (sub_eq_zero.mp b))))
  have l := root_contact h k (residual_split a z) r n x.property.1 y.property.1 e d
  exact t (marked_tangent (simple_independent a) z.property.1 z.property.2
    (diff_right h k x.property.1 y.property.1 d l) (diff_left h k x.property.1 y.property.1 d))

def recordRoot (a : AlgebraicIndependent ℚ (flat U)) (z : CentreOne U) :
    Above U z.val ↪ {B // IsRoot (U-z.val) B} where
  toFun x := ⟨part 0 (multiplier U x.val),
    (multiplier_at ⟨integral_scale a x.property.1,x.property.2⟩
      (residual_split a z) x.property.1).2⟩
  inj' x y e := separates a z x y (congrArg Subtype.val e)

theorem local_upper (a : AlgebraicIndependent ℚ (flat U)) (z : CentreOne U) :
    Nonempty (Above U z.val ↪ Fin (2^(m-1))) := by
  obtain ⟨_,_,s⟩ := frame_exists (residual_split a z)
  have n : z.val ≠ 0 := fun l => by simpa [l] using z.property.2
  obtain ⟨e⟩ := s.root_count ((central_small z.property.2).mp z.property.1).2 n
  exact ⟨(recordRoot a z).trans e.toEmbedding⟩

theorem one_bound (hm : 0 < m) :
    ∃ d ≤ 2^(m-1), weight m 1 = 2*m*d ∧
      ∀ U : ComplexMat m, AlgebraicIndependent ℚ (flat U) → ∀ z : CentreOne U,
        Nonempty (Above U z.val ≃ Fin d) := by
  obtain ⟨d,k,f⟩ := local_uniform hm
  obtain ⟨U,a,_⟩ := witnesses m
  obtain ⟨b⟩ := central_one_independent a
  let z := b.symm ⟨0,by omega⟩
  obtain ⟨e⟩ := f _ a z
  obtain ⟨i⟩ := local_upper a z
  exact ⟨d,by simpa using Fintype.card_le_of_injective _ (i.injective.comp e.symm.injective),k,f⟩

theorem rank_four_one_bound : weight 4 1 ≤ 64 ∧ 8 ∣ weight 4 1 := by
  obtain ⟨d,h,e,_⟩ := one_bound (m:=4) (by decide)
  rw [e]
  exact ⟨by omega,d,rfl⟩

end SP03.Series
end
