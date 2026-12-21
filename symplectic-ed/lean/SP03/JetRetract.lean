module
public import SP03.JetLimitSequence

/-! Symplectic retraction over the rational Hahn field. Right multiplication
by an approximate inverse square root doubles the order of the form defect.
The input matrix need not have integral entries. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Jet
open Matrix
set_option maxHeartbeats 2000000
variable {m : ℕ} {X : Mat m F} {q b : ℚ}

namespace Retraction

def defect (X : Mat m F) := Xᵀ * std m F * X - std m F
def correction (X : Mat m F) : Mat m F :=
  ((2:F)⁻¹) • (std m F * defect X)
def step (X : Mat m F) : Mat m F := X * (1 + correction X)

theorem defect_tr (X : Mat m F) : (defect X)ᵀ = -defect X := by
  simp only [defect,transpose_sub,transpose_mul,transpose_transpose,std_transpose,
    Matrix.neg_mul,Matrix.mul_neg,Matrix.mul_assoc]
  abel

theorem twice (A : Mat m F) :
    ((2:F)⁻¹) • A + ((2:F)⁻¹) • A = A := by
  ext i j : 1
  rw [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,← add_mul,
    show (2:F)⁻¹+(2:F)⁻¹=1 by norm_num,one_mul]

theorem correction_low (e : low b (defect X)) : low b (correction X) := by
  have v : low b (correction X + correction X) := by
    rw [correction,twice]
    exact jlow.left e
  intro i j r t
  have k := v i j r t
  rw [Matrix.add_apply,HahnSeries.coeff_add] at k
  exact add_self_eq_zero.mp k

theorem mul_scaled_left {K : Type} [Field K] (c : K) (A B : Mat m K) :
    (c • A) * B = c • (A*B) := Matrix.smul_mul _ _ _
theorem mul_scaled_right {K : Type} [Field K] (c : K) (A B : Mat m K) :
    A * (c • B) = c • (A*B) := Matrix.mul_smul _ _ _

theorem cancel (X : Mat m F) :
    (correction X)ᵀ * std m F + std m F * correction X = -defect X := by
  rw [correction,transpose_smul,transpose_mul,defect_tr,std_transpose,Matrix.neg_mul,
    Matrix.mul_neg,neg_neg,
    mul_scaled_left,mul_scaled_right,Matrix.mul_assoc,← Matrix.mul_assoc (std m F) (std m F),
    std_square,Matrix.mul_neg,Matrix.neg_mul,Matrix.mul_one,Matrix.one_mul,twice]

theorem difference (X : Mat m F) : step X - X = X * correction X := by
  rw [step,Matrix.mul_add,Matrix.mul_one,add_sub_cancel_left]

theorem remainder (X : Mat m F) :
    defect (step X) =
      (correction X)ᵀ * defect X + defect X * correction X +
      ((correction X)ᵀ * (std m F + defect X)) * correction X := by
  have r : std m F + defect X = Xᵀ * std m F * X := by rw [defect,add_sub_cancel]
  rw [defect,step,transpose_mul,transpose_add,transpose_one,Matrix.mul_assoc,
    Matrix.mul_assoc,← Matrix.mul_assoc (std m F) X,← Matrix.mul_assoc Xᵀ,
    ← Matrix.mul_assoc Xᵀ,← r]
  rw [Matrix.add_mul,Matrix.one_mul,Matrix.mul_add,Matrix.mul_one]
  simp only [Matrix.add_mul,Matrix.mul_add,Matrix.mul_assoc]
  have k := cancel X
  linear_combination (norm := abel) k

theorem improves (x : low q X) (e : low b (defect X)) (hb : 0 ≤ b) :
    low q (step X) ∧ low (b+b) (defect (step X)) ∧ low (q+b) (step X-X) := by
  have h := correction_low e
  have j : low (q+b) (step X-X) := by rw [difference]; exact x.mul h
  refine ⟨?_,?_,j⟩
  · simpa only [sub_add_cancel] using (j.mono (by linarith : q ≤ q+b)).add x
  · rw [remainder]
    exact ((h.tr.mul e).add (e.mul h)).add ((h.tr.right (jlow.add (e.mono hb))).mul h)


def iter (X : Mat m F) : ℕ → Mat m F
  | 0 => X
  | n+1 => step (iter X n)

theorem bounds (hb : 0 < b) (hx : low q X) (he : low b (defect X)) (n : ℕ) :
    low q (iter X n) ∧ low (b+(n:ℚ)*b) (defect (iter X n)) := by
  induction n with
  | zero => simpa [iter] using And.intro hx he
  | succ n ih =>
    have t : 0 ≤ (n:ℚ)*b := by positivity
    have r := improves ih.1 ih.2 (by linarith)
    rw [iter]
    exact ⟨r.1,r.2.1.mono (by push_cast; linarith)⟩

end Retraction

open Retraction in
theorem retract (hb : 0 < b) (hx : low q X)
    (he : low b (Xᵀ * std m F * X - std m F)) :
    ∃ Y : Mat m F, Yᵀ * std m F * Y = std m F ∧ low (q+b) (Y-X) := by
  have u := bounds hb hx he
  have step_estimate (n : ℕ) :
      low (q+b+(n:ℚ)*b) (iter X (n+1) - iter X n) := by
    have r := improves (u n).1 (u n).2 (by positivity)
    rw [iter,add_assoc]
    exact r.2.2
  obtain ⟨Y,t,k⟩ := (affine (q+b) hb).assemble step_estimate
  have approx : Tends (fun n => (iter X n)ᵀ * std m F * iter X n) (std m F) :=
    (affine b hb).tends (fun n => (u n).2)
  exact ⟨Y,((t.tr.mul (Tends.const _)).mul t).equal approx (fun _ => rfl),
    by simpa [iter] using k 0⟩

#print axioms retract
end SP03.Series.Jet

