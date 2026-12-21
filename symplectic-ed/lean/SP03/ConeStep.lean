module
public import SP03.TransverseTrace

/-! The first possible positive exponent of a scaled symplectic series.
All operations here are exact Hahn coefficient identities. -/
@[expose] public section
noncomputable section
namespace SP03.Series
open Matrix HahnSeries
variable {m : ℕ} {H P Q V D U Z : ComplexMat m}
  {X Y A B : Mat m F} {p q : ℚ}

theorem data_mul (A B : ComplexMat m) : datum (A*B) = datum A * datum B :=
  map_mul (C : ℂ →+* F).mapMatrix _ _
theorem data_adj (A : ComplexMat m) : datum (sharp A) = sharp (datum A) := map_sharp (C : ℂ →+* F) A
theorem data_flip (A : ComplexMat m) : datum (flipJ A) = flipJ (datum A) := map_flip (C : ℂ →+* F) A
theorem data_nil : datum (0 : ComplexMat m) = 0 := map_zero (C : ℂ →+* F).mapMatrix
theorem data_one : datum (1 : ComplexMat m) = 1 := map_one (C : ℂ →+* F).mapMatrix
theorem data_off (n : q ≠ 0) (A : ComplexMat m) : part q (datum A) = 0 :=
  Matrix.ext fun _ _ => coeff_single_of_ne n

theorem part_shift (A : Mat m F) (p : ℚ) : part (p+1) (scale A)=part p A := by
  ext i j
  change (HahnSeries.single (1:ℚ) (1:ℂ) * A i j).coeff (p+1) = _
  rw [coeff_single_mul,add_sub_cancel_right,one_mul]
  rfl

theorem part_unit (l : p ≤ 1) (P : ComplexMat m) :
    part (p+p) (scale (scale (datum P))) = if p=1 then P else 0 := by
  split
  next e => rw [e,part_shift,show (1:ℚ)=0+1 by norm_num,part_shift,part_data]
  next e => exact low_iff.mp (datum_low P).scale'.scale' _ (by grind)

structure ConeStep (H : ComplexMat m) (A : Mat m F) (p : ℚ) : Prop where
  base : over H A
  order : low p (A-datum H)
  pos : 0 < p
  bound : p ≤ 1
  left : sharp A*A=scale (scale 1)
  right : A*sharp A=scale (scale 1)
  iso : sharp H*H=0
  rev : H*sharp H=0

theorem ConeStep.adj (a : ConeStep H A p) : ConeStep (sharp H) (sharp A) p := by
  refine ⟨⟨a.base.1.adj,by rw [part_adj a.base.1,a.base.2]⟩,?_,a.pos,a.bound,
    by rw [sharp_sharp,a.right],by rw [sharp_sharp,a.left],
    by rw [sharp_sharp,a.rev],by rw [sharp_sharp,a.iso]⟩
  rw [data_adj,← sharp_sub]
  exact a.order.adj

theorem ConeStep.coeff (a : ConeStep H A p) :
    part p (A-datum H) = part p A := by rw [part_sub,data_off a.pos.ne',sub_zero]

theorem ConeStep.linear (a : ConeStep H A p) :
    sharp (part p A)*H+sharp H*part p A=0 := by
  have e : sharp (A-datum H)*A + sharp (datum H)*(A-datum H) = scale (scale 1) := by
    rw [sharp_sub,Matrix.sub_mul,Matrix.mul_sub,← data_adj,← data_mul,a.iso,data_nil,a.left]
    abel
  have t := congrArg (part p) e
  have r : part p (scale (scale (1:Mat m F)))=0 := by
    rw [← data_one]
    exact low_iff.mp (datum_low _).scale'.scale' _ (by linarith [a.bound])
  rw [part_add,right_part a.order.adj a.base.1,left_part (datum_low _).adj a.order,
    part_adj a.order,part_adj (datum_low _),a.coeff,a.base.2,part_data,r] at t
  exact t

theorem ConeStep.inf (a : ConeStep H A p) : Infinitesimal H (part p A) := by
  have t := a.adj.linear
  rw [← a.adj.coeff,data_adj,← sharp_sub,part_adj a.order,a.coeff,sharp_sharp,sharp_sharp] at t
  exact ⟨a.linear,t⟩

theorem ConeStep.restrict (a : ConeStep H A p) (h : Cut H P) :
    low p (A*datum P) ∧ part p (A*datum P) = part p A*P := by
  have e : A*datum P=(A-datum H)*datum P := by
    rw [Matrix.sub_mul,← data_mul,h.zero,data_nil,sub_zero]
  rw [e]
  exact ⟨a.order.right (datum_low _),by rw [right_part a.order (datum_low _),a.coeff,part_data]⟩

theorem ConeStep.quadratic (a : ConeStep H A p) (h : Cut H P) :
    P*(sharp (part p A)*part p A)*P = if p=1 then P else 0 := by
  obtain ⟨l,t⟩ := a.restrict h
  have e : sharp (A*datum P)*(A*datum P)=scale (scale (datum P)) := by
    rw [sharp_mul,← data_adj,h.self,Matrix.mul_assoc,← Matrix.mul_assoc (sharp A),a.left]
    have mul {L : Type} [Field L] (s : L) (M : Mat m L) :
        M * ((s • (s • (1:Mat m L))) * M) = s • (s • (M*M)) := by
      rw [Matrix.smul_mul,Matrix.smul_mul,one_mul,Matrix.mul_smul,Matrix.mul_smul]
    unfold scale
    rw [mul,← data_mul,h.sq]
  have k := congrArg (part (p+p)) e
  rw [part_mul l.adj l,part_adj l,t,sharp_mul,h.self,part_unit a.bound] at k
  simpa only [Matrix.mul_assoc] using k

theorem ConeStep.reverse_quad (a : ConeStep H A p) (h : Cut H P) (g : Cut (sharp H) Q) :
    compress P Q (part p A)*sharp (compress P Q (part p A)) = if p=1 then Q else 0 := by
  rw [compressed_reverse h g a.inf]
  have k := a.adj.quadratic g
  rw [← a.adj.coeff,data_adj,← sharp_sub,part_adj a.order,a.coeff,sharp_sharp] at k
  exact k

theorem ConeStep.residual (a : ConeStep H A p) (h : Cut H P) (g : Cut (sharp H) Q)
    (v : over V B) (n : Normal H V) (b : sharp A*B=sharp B*A) :
    sharp (compress P Q (part p A))*compress P Q V =
    sharp (compress P Q V)*compress P Q (part p A) := by
  rw [compressed_product h g (a.inf.vanish h).1 (n.vanish h).2,
    compressed_product h g (n.vanish h).1 (a.inf.vanish h).2]
  obtain ⟨l,t⟩ := a.restrict h
  have e : sharp (A*datum P)*B*datum P=datum P*(sharp B*(A*datum P)) := by
    rw [sharp_mul,← data_adj,h.self,Matrix.mul_assoc _ (sharp A) B,b,Matrix.mul_assoc,Matrix.mul_assoc]
  have k := congrArg (part p) e
  rw [right_part (l.adj.right v.1) (datum_low _),right_part l.adj v.1,
    left_part (datum_low _) (v.1.adj.left l),left_part v.1.adj l,part_adj l,t,
    part_adj v.1,v.2,part_data] at k
  simpa only [sharp_mul,h.self,Matrix.mul_assoc] using k

end SP03.Series
end
