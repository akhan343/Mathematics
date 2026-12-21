module
public import SP03.JetRight

/-! Simultaneous retraction of a matrix and its product with a possibly unbounded multiplier. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Jet
open Matrix
set_option maxHeartbeats 2000000
variable {m : ℕ} {d : Idx m → ℂ} {V : ComplexMat m} {p q a b : ℚ} {U W X Y : Mat m F}

open Retraction

theorem Tends.low_at {A : Mat m F} {s : ℕ → Mat m F}
    (h : Tends s A) (l : ∀ n, low q (s n-X)) : low q (A-X) := by
  obtain ⟨n,k⟩ := (h q).exists
  simpa only [sub_sub_sub_cancel_left] using (l n).sub k

/-- The right Newton factor never crosses the test matrix B. -/
theorem retract_product {B : Mat m F} (hb : 0 < b) (hx : low q X)
    (he : low b (defect X)) (v : low q (B * X)) :
    ∃ Z : Mat m F, Sp Z ∧ low (q+b) (Z-X) ∧ low (q+b) (B * Z - B * X) := by
  have u := bounds hb hx he
  have step_estimate (n : ℕ) :
      low (q+b+(n:ℚ)*b) (iter X (n+1) - iter X n) := by
    rw [iter,add_assoc]
    exact (improves (u n).1 (u n).2 (by positivity)).2.2
  obtain ⟨Z,t,k⟩ := (affine (q+b) hb).assemble step_estimate
  have approx : Tends (fun n => (iter X n)ᵀ * std m F * iter X n) (std m F) :=
    (affine b hb).tends (fun n => (u n).2)
  refine ⟨Z,((t.tr.mul (Tends.const _)).mul t).equal approx (fun _ => rfl),
    by simpa [iter] using k 0,((Tends.const B).mul t).low_at ?_⟩
  intro n
  induction n with
  | zero => rw [iter,sub_self]; exact low_zero _
  | succ n ih =>
    have g : low q (B * iter X n) := by
      simpa only [sub_add_cancel] using (ih.mono (by linarith : q ≤ q+b)).add v
    have w : low b (Retraction.correction (iter X n)) :=
      correction_low ((u n).2.mono (le_add_of_nonneg_right (by positivity)))
    rw [iter,Retraction.step,← Matrix.mul_assoc,Matrix.mul_add,Matrix.mul_one,add_sub_right_comm]
    exact ih.add (g.mul w)

theorem correct_normal {S : Mat m F} (hb : 0 < b) (hx : low q X) (hu : low q U)
    (e : low b (defect Xᵀ)) (s : skew S) (h : low (q+b) (X + std m F * X * S - U)) :
    ∃ Y V, critical V Y ∧ low (q+b) (Y-X) ∧ low (q+b) (V-U) := by
  have k : low q (std m F * X * S) := by
    convert ((h.mono (by linarith : q ≤ q+b)).add hu).sub hx using 1
    abel
  have w := (jlow.left k).neg
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,std_square,Matrix.neg_mul,Matrix.one_mul,
    Matrix.neg_mul,neg_neg] at w
  have j := w.tr
  rw [transpose_mul] at j
  obtain ⟨Z,t,l,r⟩ := retract_product hb hx.tr e j
  have z : Sp Zᵀ := by simpa only [Sp,transpose_transpose] using sp_reverse t
  have m := l.tr
  have n := r.tr
  rw [transpose_sub,transpose_transpose] at m
  rw [transpose_sub,transpose_mul,transpose_mul,transpose_transpose,transpose_transpose] at n
  refine ⟨Zᵀ,Zᵀ + std _ F * Zᵀ * S,polynomial_system.mpr ⟨z,?_⟩,m,?_⟩
  · rw [multiplier_extract z rfl s,skew,transpose_neg,show Sᵀ = _ from s]
  convert (m.add (jlow.left n)).add h using 1
  rw [Matrix.mul_sub,← Matrix.mul_assoc,← Matrix.mul_assoc]
  abel

theorem correct_right (hq : q ≤ 0) (hb : 0 < b) (hx : low q X) (hu : low 0 U)
    (e : low b (rightEqs U X)) :
    ∃ Y V, critical V Y ∧ low (q+b) (Y-X) ∧ low (q+b) (V-U) := by
  obtain ⟨S,s,h⟩ := right_approx hx (hu.mono hq) e
  exact correct_normal hb hx (hu.mono hq) (split_right e).1 s h

#print axioms retract_product
#print axioms correct_normal
#print axioms correct_right

end SP03.Series.Jet
end
