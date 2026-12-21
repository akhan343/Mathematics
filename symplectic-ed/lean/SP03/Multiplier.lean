module
public import SP03.MarkedTangent

/-! Integral multipliers even at a simple zero plane. -/
@[expose] public section
noncomputable section
namespace SP03.Series
open Matrix
variable {m : ℕ} {U Z V : ComplexMat m} {X Y A B : Mat m F} {q : ℚ}

def multiplier (U : ComplexMat m) (X : Mat m F) :=
  Pencil.Z (std m F) (input U X) X
def alternating (A : Mat m F) := Pencil.M (std m F) A

theorem lin_identity {L : Type} [Field L] [CharZero L] {V X : Mat m L}
    (h : linearCrit V X) (s : L) :
    (s • X) * std m L * Pencil.Z (std m L) V X = -(s • (std m L * V)) ∧
    Vᵀ * (s • X) = std m L * (s • Pencil.Z (std m L) V X) * std m L := by
  constructor
  · obtain ⟨b,K,⟨k,e⟩,_⟩ := linear_normal.mp h
    have r : (V)ᵀ * X * std m L = -K := by
      simpa only [residual,add_sub_cancel_left] using
        (multiplier_extract b (congrArg (X+·) e) k)
    rw [Pencil.Z,r,e]
    rw [Matrix.mul_assoc,← Matrix.mul_assoc (std m L) (std m L),std_square,neg_mul_neg,one_mul,
      ← Matrix.mul_assoc (std m L) (std m L * X),← Matrix.mul_assoc (std m L) (std m L),
      std_square,neg_mul,one_mul,neg_mul,smul_neg,neg_neg,Matrix.smul_mul]
  · rw [Pencil.Z,Matrix.mul_smul,Matrix.mul_smul,Matrix.smul_mul,
      ← Matrix.mul_assoc (std m L) (std m L),std_square,neg_mul,one_mul,neg_mul,
      Matrix.mul_assoc ((V)ᵀ * X),std_square,mul_neg,mul_one,neg_neg]

theorem multi_rel (c : critical (rescaled U) X) :
    SelfAdj (multiplier U X) ∧ multiplier U X * multiplier U X = alternating (input U X) ∧
    scale X * std m F * multiplier U X = -scale (std m F * input U X) ∧
    (input U X)ᵀ * scale X = std m F * scale (multiplier U X) * std m F := by
  have h : linearCrit (input U X) X := (input_linear nonzero (datum U) X).mp c
  obtain ⟨s,t⟩ := Pencil.square h
  exact ⟨s,t,lin_identity h parameter⟩

theorem low.neg (a : low q A) : low q (-A) := by
  intro i j r l
  change -(A i j).coeff r = 0
  rw [a i j r l,neg_zero]

@[simp] theorem part_neg (q : ℚ) (A : Mat m F) : part q (-A) = -part q A := rfl

theorem over.input0 (x : over Z (scale X)) (U : ComplexMat m) :
    over (U-Z) (input U X) :=
  ⟨(datum_low U).sub x.1,by rw [input,part_sub,part_data,x.2]⟩

theorem over.alt (a : over V A) : over (op V) (alternating A) := by
  obtain ⟨l,e⟩ := a
  refine ⟨(jlow.left ((l.tr.right jlow).right l)).neg,?_⟩
  rw [alternating,Pencil.M,part_neg,left_part jlow ((l.tr.right jlow).right l),
    right_part (l.tr.right jlow) l,right_part l.tr jlow,jpart,part_transpose,e]
  rfl

theorem SelfAdj.part_self (s : SelfAdj A) (l : low q A) : SelfAdj (part q A) := by
  have h := congrArg (part q) s
  rwa [right_part l.tr jlow,left_part jlow l,jpart,part_transpose] at h

theorem integral_root (s : SplitResidual V) (t : over (op V) B)
    (a : SelfAdj A) (e : A*A = B) : low 0 A := by
  by_contra bad
  obtain ⟨q,l,n⟩ := leading (show A ≠ 0 by
    rintro rfl
    exact bad (by intro; intros; rfl))
  have neg : q < 0 := lt_of_not_ge fun k => bad (l.mono k)
  have nil : part q A * part q A = 0 := by
    rw [← part_mul l l,e]
    exact low_iff.mp t.1 _ (by linarith)
  have c : A*B = B*A := by rw [← e,Matrix.mul_assoc]
  have f := congrArg (part q) c
  rw [right_part l t.1,left_part t.1 l,t.2] at f
  obtain ⟨_,_,g⟩ := frame_exists s
  exact n (g.nil_zero (a.part_self l) f nil)

theorem multiplier_at (x : over Z (scale X)) (s : SplitResidual (U-Z))
    (c : critical (rescaled U) X) :
    low 0 (multiplier U X) ∧ IsRoot (U-Z) (part 0 (multiplier U X)) := by
  obtain ⟨a,e,_⟩ := multi_rel c
  have t := (x.input0 U).alt
  have l := integral_root s t a e
  exact ⟨l,a.part_self l,by rw [← right_part l l,e,t.2]⟩

theorem self_sub (s : SelfAdj A) (t : SelfAdj B) : SelfAdj (A-B) := by
  unfold SelfAdj at *
  rw [transpose_sub,Matrix.sub_mul,Matrix.mul_sub,s,t]

theorem alt_low (a : low 0 A) (b : low 0 B) (d : low q (A-B)) :
    low q (alternating A - alternating B) := by
  have e : alternating A - alternating B =
      -(std m F * ((A-B)ᵀ * std m F * A + Bᵀ * std m F * (A-B))) := by
    simp only [alternating,Pencil.M,transpose_sub,Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_add]
    abel
  rw [e]
  exact (jlow.left (((d.tr.right jlow).right a).add ((b.tr.right jlow).left d))).neg

theorem input_diff (U : ComplexMat m) (X Y : Mat m F) :
    input U X - input U Y = -(scale X - scale Y) := by unfold input; abel

theorem root_contact (x : over Z (scale X)) (y : over Z (scale Y))
    (s : SplitResidual (U-Z)) (h : (U-Z)*Zᵀ = 0) (n : Z ≠ 0)
    (c : critical (rescaled U) X) (b : critical (rescaled U) Y)
    (e : part 0 (multiplier U X) = part 0 (multiplier U Y)) (d : low q (scale X - scale Y)) :
    low q (multiplier U X - multiplier U Y) := by
  obtain ⟨sx,xx,kx,_⟩ := multi_rel c
  obtain ⟨sy,yy,ky,_⟩ := multi_rel b
  obtain ⟨lx,rx⟩ := multiplier_at x s c
  obtain ⟨ly,_⟩ := multiplier_at y s b
  by_contra bad
  obtain ⟨p,l,ne⟩ := leading (show multiplier U X - multiplier U Y ≠ 0 from fun t =>
    bad (by rw [t]; intro; intros; rfl))
  have lt : p < q := lt_of_not_ge fun t => bad (l.mono t)
  have v : low q (input U X - input U Y) := by rw [input_diff]; exact d.neg
  have u := alt_low (x.input0 U).1 (y.input0 U).1 v
  have t := low_iff.mp u p lt
  have sub (A B : Mat m F) : A*A-B*B = (A-B)*A+B*(A-B) := by
    rw [Matrix.sub_mul,Matrix.mul_sub]; abel
  rw [← xx,← yy,sub,part_add,right_part l lx,left_part ly l,← e] at t
  have k : scale X * std m F * (multiplier U X - multiplier U Y) =
      -scale (std m F * (input U X - input U Y)) -
      (scale X - scale Y) * std m F * multiplier U Y := by
    rw [Matrix.mul_sub,kx,Matrix.mul_sub,scale_sub,Matrix.sub_mul,Matrix.sub_mul,ky]
    abel
  have z := congrArg (part p) k
  rw [left_part (x.1.right jlow) l,right_part x.1 jlow,x.2,jpart,
    low_iff.mp (((jlow.left v).scaled.neg).sub ((d.right jlow).right ly)) _ lt] at z
  obtain ⟨_,_,g⟩ := frame_exists s
  exact ne (g.rigid h n rx ((self_sub sx sy).part_self l) t z)

end SP03.Series
end
