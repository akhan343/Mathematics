module
public import SP03.ConeStep

/-! No scaled critical branch moves before exponent one, regardless of
the rank or spectral type of its limit. -/
@[expose] public section
noncomputable section
namespace SP03.Series
open Matrix HahnSeries
variable {m : ℕ} {U Z V H P Q : ComplexMat m} {X Y : Mat m F} {p : ℚ}

theorem scaled_grams {L : Type} [Field L] {X : Mat m L} (x : Sp X) (s : L) :
    let A := flipJ (s • X)
    sharp A*A=s • (s • (1:Mat m L)) ∧ A*sharp A=s • (s • (1:Mat m L)) := by
  have e := sharp_sp.mp (sp_flip x)
  simp only [flip_smul,sharp_smul,Matrix.mul_smul,Matrix.smul_mul,e,
    mul_eq_one_comm.mp e,and_self]

theorem linear_forward {L : Type} [Field L] [CharZero L] {X B : Mat m L}
    (h : linearCrit B X) (s : L) : sharp (flipJ (s • X))*B=sharp B*flipJ (s • X) := by
  have i : sharp B*flipJ X = Pencil.Z (std m L) B X := by
    simp only [sharp,flipJ,Pencil.Z,Matrix.mul_assoc,← Matrix.mul_assoc (std m L) (std m L),
      std_square,neg_mul,one_mul,mul_neg,neg_neg]
  have e := sharp_self.mp (Pencil.square h).1
  rw [← i,sharp_mul,sharp_sharp] at e
  rw [flip_smul,sharp_smul,Matrix.smul_mul,Matrix.mul_smul,e]

theorem step_of_critical (a : AlgebraicIndependent ℚ (flat U)) (c : critical (rescaled U) X)
    (d : low p (scale X-datum (limit X))) (b : 0 < p) (l : p ≤ 1) :
    ConeStep (flipJ (limit X)) (flipJ (scale X)) p := by
  have i := integral_scale a c
  obtain ⟨z,w⟩ := central_isotropic (central_at a c)
  obtain ⟨g,k⟩ := scaled_grams c.1 parameter
  refine ⟨⟨i.flip,part_flip i⟩,?_,b,l,g,k,z,w⟩
  rw [data_flip]
  simpa only [flipJ,Matrix.mul_sub,Matrix.sub_mul] using d.flip

theorem branch_residual (c : critical (rescaled U) X) :
    sharp (flipJ (scale X))*input U X = sharp (input U X)*flipJ (scale X) :=
  linear_forward ((input_linear nonzero (datum U) X).mp c) parameter

theorem part_flip_all (p : ℚ) (X : Mat m F) : part p (flipJ X)=flipJ (part p X) := by
  have e (A : ComplexMat m) (B : Mat m F) :
      part p (datum A * B) = A * part p B ∧ part p (B * datum A) = part p B * A := by
    constructor <;> ext i j <;>
      simp [part,datum,Matrix.mul_apply,HahnSeries.coeff_sum,HahnSeries.C,
        coeff_mul_single]
  rw [flipJ,std_const,(e _ _).2,(e _ _).1]
  rfl

theorem price_trace (V E : ComplexMat m) :
    (sharp (flipJ E)*V).trace = -pairing V E := by
  rw [sharp_flip,neg_mul,trace_neg,← trace_transpose,transpose_mul,transpose_transpose]
  rfl

theorem detects_motion (a : AlgebraicIndependent ℚ (flat U)) (c : critical (rescaled U) X)
    (b : 0 < p) (d : low p (scale X-datum (limit X)))
    (t : pairing (U-limit X) (part p (scale X)) = 0) : part p (scale X-datum (limit X)) = 0 := by
  have i : over (limit X) (scale X) := ⟨integral_scale a c,rfl⟩
  have j : over (limit X) (datum (limit X)) := ⟨datum_low _,part_data _⟩
  have e := price (U:=U) i j d (by rw [part_sub,data_off b.ne',sub_zero,t])
  have r : datum (limit X) - datum U = datum (limit X-U) :=
    (map_sub (C : ℂ →+* F).mapMatrix _ _).symm
  have f : (value (datum U) (datum (limit X))).coeff p = 0 := by
    rw [value,pairing,r,show (datum (limit X-U))ᵀ = datum (limit X-U)ᵀ from rfl,
      ← data_mul,trace_part,data_off b.ne',trace_zero]
  rw [coeff_sub,f,sub_zero] at e
  ext i j
  obtain ⟨δ,g⟩ := independent_free a (flat (Matrix.single i j 1))
  have v (k l) : δ (U k l) = Matrix.single i j (1:ℂ) k l := g (k,l)
  have h := coeff_diff 0 δ (value (datum U) (scale X)) p
  rw [e,map_zero,mul_zero,add_zero,derivative_coordinate c i j δ v,
    two_mul,coeff_neg,coeff_add,Matrix.sub_apply,coeff_sub,show (datum U i j).coeff p = 0
      from coeff_single_of_ne b.ne',sub_zero,neg_eq_zero] at h
  rw [part_sub,data_off b.ne',sub_zero]
  exact add_self_eq_zero.mp h

theorem early_zero (a : AlgebraicIndependent ℚ (flat U)) (c : critical (rescaled U) X)
    (b : 0 < p) (l : p < 1) (d : low p (scale X-datum (limit X))) :
    part p (scale X-datum (limit X)) = 0 := by
  have s := step_of_critical a c d b l.le
  obtain ⟨P,h⟩ := exists_cut s.iso s.rev
  obtain ⟨Q,g⟩ := exists_cut (H:=sharp (flipJ (limit X))) (by rw [sharp_sharp,s.rev])
    (by rw [sharp_sharp,s.iso])
  have n := central_normal (central_at a c)
  have i : over (limit X) (scale X) := ⟨integral_scale a c,rfl⟩
  have r := s.residual h g (i.input0 U) n (branch_residual c)
  have y := s.reverse_quad h g
  rw [ite_eq_right l.ne] at y
  have t := isotropic_price y r
  rw [compressed_trace h g s.inf n,part_flip_all,price_trace,neg_eq_zero] at t
  exact detects_motion a c b d t

theorem first_order (a : AlgebraicIndependent ℚ (flat U)) (c : critical (rescaled U) X) :
    low 1 (scale X-datum (limit X)) := by
  by_contra f
  obtain ⟨q,d,n⟩ := leading (show scale X-datum (limit X) ≠ 0 by
    intro e
    apply f
    rw [e]
    exact low_iff.mpr fun _ _ => part_zero _)
  have i : over (limit X) (scale X) := ⟨integral_scale a c,rfl⟩
  have j : over (limit X) (datum (limit X)) := ⟨datum_low _,part_data _⟩
  have b : 0 < q := lt_of_not_ge fun e => n (by rw [part_sub,i.agree j e,sub_self])
  exact n (early_zero a c b (lt_of_not_ge fun e => f (d.mono e)) d)

end SP03.Series
end
