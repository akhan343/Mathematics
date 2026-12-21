module
public import SP03.SmallPencil

/-! A square root on a split pencil is central in the full commutant of its square. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Small
open Matrix Pencil
variable {m : ℕ} {V U Y M L : ComplexMat m} {e : ℂ}

theorem central_root (p : Split V) (r : IsRoot V M) :
    IsUnit M ∧ ∀ L, L * op V = op V * L → L * M = M * L := by
  obtain ⟨R,d,⟨i,n⟩,s,g⟩ := p
  have f : Frame V R d := by
    have l := sharp_sp.mp s
    refine ⟨Matrix.isUnit_det_of_left_inverse l,s,i,?_⟩
    have eq : Rᵀ * gram V * R = jd d := by simpa [gram,Matrix.mul_assoc] using g
    rw [op,neg_mul,← show R * std m ℂ * Rᵀ = _ from sp_reverse s]
    rw [Matrix.mul_assoc,Matrix.mul_assoc,← Matrix.mul_assoc Rᵀ,eq,jd,
      Matrix.mul_assoc,← Matrix.mul_assoc (std m ℂ),std_square]
    simp
  have u := (Matrix.isUnit_iff_isUnit_det R).mpr f.unit
  obtain ⟨w,b,k⟩ := f.codes r
  constructor
  · have a : IsUnit (paired w) := by
      rw [Matrix.isUnit_iff_isUnit_det,paired_diag,det_diagonal]
      apply isUnit_iff_ne_zero.mpr
      apply Finset.prod_ne_zero_iff.mpr
      intro j _ z
      exact n (halfIdx j) (by rw [← k,z,mul_zero])
    exact isUnit_of_mul_isUnit_left (by rw [b]; exact u.mul a : IsUnit (M*R))
  intro L h
  let H := sharp R * L * R
  have hr : R * H = L * R := by
    rw [show H=sharp R*L*R from rfl,← Matrix.mul_assoc,← Matrix.mul_assoc,
      mul_eq_one_comm.mp (sharp_sp.mp s),one_mul]
  have x : H * paired d = paired d * H := by
    apply u.mul_left_cancel
    rw [← Matrix.mul_assoc,hr,Matrix.mul_assoc,← f.acts,← Matrix.mul_assoc,h,
      Matrix.mul_assoc,← hr,← Matrix.mul_assoc,f.acts,Matrix.mul_assoc]
  have y : H * paired w = paired w * H := by
    ext a c
    have z := congrArg (fun A => A a c) x
    rw [pair_apply,paired_diag,diagonal_mul] at z
    rw [pair_apply,paired_diag,diagonal_mul,mul_comm]
    by_cases l : H a c=0
    · simp [l]
    rw [i (mul_right_cancel₀ l ((mul_comm _ _).trans z))]
  apply u.mul_right_cancel
  rw [Matrix.mul_assoc,Matrix.mul_assoc,b,← hr,← Matrix.mul_assoc M R,b,← Matrix.mul_assoc,
    ← hr,Matrix.mul_assoc,y,Matrix.mul_assoc]

theorem rot_iff (M : ComplexMat m) :
    rot M = M ↔ std m ℂ * M = M * std m ℂ := by
  constructor
  · intro a
    simpa [rot,flipJ,Matrix.mul_assoc] using congrArg (· * std m ℂ) a
  intro h
  rw [rot,flipJ,h,Matrix.mul_assoc,std_square,mul_neg,mul_one,neg_neg]

def height (V Y : ComplexMat m) := Sp Y ∧ sharp Y * V = sharp V * Y

theorem hroot (h : height V Y) : IsRoot V (sharp Y * V) := by
  refine ⟨sharp_self.mpr (by rw [sharp_mul,sharp_sharp,h.2]),?_⟩
  calc
    _ = sharp V * Y * (sharp Y * V) := by rw [← h.2]
    _ = sharp V * V := by
      rw [Matrix.mul_assoc,← Matrix.mul_assoc Y,mul_eq_one_comm.mp (sharp_sp.mp h.1),one_mul]
    _ = _ := by simp only [op,gram,sharp,neg_mul,Matrix.mul_assoc]

theorem hrot (s : e*e=1) (p : Split V) (z : rot V = e • V) (h : height V Y) :
    rot Y = e • Y := by
  obtain ⟨u,t⟩ := central_root p (hroot h)
  have ov : rot (op V) = op V := by
    have o : op V = sharp V * V := by simp only [op,gram,sharp,neg_mul,Matrix.mul_assoc]
    rw [o,rot_mul,rot_adj,z,sharp_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,s,one_smul]
  have a := (rot_iff _).mpr (t _ ((rot_iff _).mp ov))
  have k : Y * (sharp Y * V) = V := by
    rw [← Matrix.mul_assoc,mul_eq_one_comm.mp (sharp_sp.mp h.1),one_mul]
  have b := congrArg rot k
  rw [rot_mul,a,z] at b
  exact u.mul_right_cancel (by rw [b,Matrix.smul_mul,k])

theorem regular_height (p : Split V) (h : height V Y)
    (a : sharp L + L = 0) (b : sharp (Y * L) * V = sharp V * (Y * L)) : L = 0 := by
  obtain ⟨u,t⟩ := central_root p (hroot h)
  let M := sharp Y * V
  have r : -(L * M) = M * L := by
    rw [sharp_mul,eq_neg_of_add_eq_zero_left a,neg_mul,neg_mul,Matrix.mul_assoc,← Matrix.mul_assoc (sharp V),← h.2] at b
    exact b
  have c : L*M=M*L := t _ (by
    rw [← (hroot h).2]
    change L*(M*M) = M*M*L
    rw [← Matrix.mul_assoc,neg_eq_iff_eq_neg.mp r,neg_mul,Matrix.mul_assoc,
      ← mul_neg,r,Matrix.mul_assoc M M])
  apply u.mul_right_cancel
  rw [zero_mul]
  rw [← c] at r
  ext i j
  exact add_self_eq_zero.mp (eq_neg_iff_add_eq_zero.mp (congrArg (fun A => A i j) r.symm))

end SP03.Series.Small
end
