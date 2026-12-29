module
public import FR09.Contraction
import all FR09.Contraction

/-!
# Reduced correlation certificates

A phase coordinate can occur many times. The expansion may cost up to √(2d)
in Euclidean norm, and k readings suffice when they separate zero on the
resulting deformations. The singular value scale h is independent of d and k.
-/
@[expose] public section
noncomputable section
namespace FR09.Cert

/-- Phase increments and real readings. Separation is a condition on a
specific pair of anchors, imposed in `Reduction.Separates`. -/
structure Reduction (G κ ι : Type*) [Fintype G] [AddCommGroup G] [Fintype κ] where
  expand : Vec κ →ₗ[ℝ] Vec (G ⊕ G)
  paired : ∀ x j, expand x (.inl (-j)) = -expand x (.inl j)
  energy : ∀ x, ‖expand x‖ ≤ Real.sqrt (2 * Fintype.card G) * ‖x‖
  shift : ι → G
  projection : ι → ℂ →ₗ[ℝ] ℝ
  bounded : ∀ i z, |projection i z| ≤ ‖z‖

variable {G κ ι : Type*} [Fintype G] [AddCommGroup G] [Fintype κ] [Fintype ι]

namespace Reduction
variable (w : Reduction G κ ι)

def Separates (a b : G → ℂ) : Prop :=
  ∀ x, let c := corr (phaseA a (w.expand x)) (phaseB b (w.expand x))
       (∀ i, w.projection i (c (w.shift i)) = 0) → ∀ s, s ≠ 0 → c s = 0

def residual (z : G ⊕ G → ℂ) (x : Vec κ) : Vec ι :=
  WithLp.toLp 2 fun i => w.projection i (R z (perm (w.shift i)) (w.expand x))

def linearPart (z : G ⊕ G → ℂ) (x : Vec κ) : Vec ι :=
  WithLp.toLp 2 fun i => w.projection i (L z (perm (w.shift i)) (w.expand x))

def linearization (z : G ⊕ G → ℂ) : Vec κ →ₗ[ℝ] Vec ι where
  toFun := w.linearPart z
  map_add' x y := by
    ext i
    simp [linearPart, L_add]
  map_smul' r x := by
    ext i
    simp only [linearPart, map_smul, L_smul, RingHom.id_apply, PiLp.smul_apply]

/-- The exact matrix corresponding to the reduced linear term at the anchor. -/
def jacobian [DecidableEq κ] (z : G ⊕ G → ℂ) : Matrix ι κ ℝ :=
  Matrix.toEuclideanLin.symm (w.linearization z)

omit [Fintype ι] in
theorem jacobian_entry [DecidableEq κ] (z : G ⊕ G → ℂ) (i : ι) (j : κ) :
    w.jacobian z i j = w.linearPart z (EuclideanSpace.single j 1) i := by
  have h : (w.jacobian z).toEuclideanLin (EuclideanSpace.single j 1) =
      w.linearPart z (EuclideanSpace.single j 1) := by
    rw [jacobian, LinearEquiv.apply_symm_apply]
    rfl
  rw [← h, eval_act]
  simp [EuclideanSpace.single, PiLp.single_apply]

omit [Fintype ι] in
theorem frame_of_zero {a b : G → ℂ} (hab : Admissible a b) (hsep : w.Separates a b)
    {x : Vec κ} (hx : w.residual (Sum.elim a b) x = 0) : ExistsETF (Fintype.card G) := by
  classical
  have hadm : Admissible (phaseA a (w.expand x)) (phaseB b (w.expand x)) := {
    zero := by simp [phaseA,hab.zero]
    reflection j := by simp [phaseA,hab.reflection,w.paired]
    unitA j hj := by simp [phaseA,hab.unitA j hj]
    unitB j := by simp [phaseB,hab.unitB] }
  apply complementary_frame hadm
  intro s
  by_cases hs : s = 0
  · simpa [hs] using corr_zero hadm
  rw [ite_eq_right hs]
  refine hsep x ?_ s hs
  intro i
  rw [phase_corr]
  exact congrArg (fun v : Vec ι => v i) hx

theorem secant {z : G ⊕ G → ℂ} (hz : ∀ j, ‖z j‖ ≤ 1) (x y : Vec κ) :
    ‖w.residual z x - w.residual z y - w.linearPart z (x-y)‖ ≤
      16 * Fintype.card G * Real.sqrt (Fintype.card ι) * (‖x‖ + ‖y‖) * ‖x-y‖ := by
  rw [show 16 * Fintype.card G * Real.sqrt (Fintype.card ι) * (‖x‖ + ‖y‖) * ‖x-y‖ =
      Real.sqrt (Fintype.card ι) * (16 * Fintype.card G * (‖x‖ + ‖y‖) * ‖x-y‖) by ring]
  apply uniform_bound (by positivity) (by positivity) (Real.sq_sqrt (by positivity)).symm.le
  intro i
  simp only [residual, linearPart, PiLp.sub_apply, ← map_sub]
  apply (w.bounded i _).trans
  have h := R_secant hz (perm (w.shift i)) (w.expand x) (w.expand y)
  rw [← map_sub] at h
  refine h.trans ?_
  calc
    _ ≤ 8 * (Real.sqrt (2 * Fintype.card G) * ‖x‖ + Real.sqrt (2 * Fintype.card G) * ‖y‖) *
        (Real.sqrt (2 * Fintype.card G) * ‖x-y‖) := by
      gcongr <;> apply w.energy
    _ = _ := by
      rw [← mul_add, show ∀ a b c : ℝ, 8 * (a*b) * (a*c) = 8 * a^2 * b * c by intros; ring,
        Real.sq_sqrt (by positivity)]
      ring

end Reduction

variable [DecidableEq ι] [DecidableEq κ]

/-- The reduced Gram tests and a small residual certify an exact zero.
The readout count k need only be positive. -/
theorem zero_of_reduced_gram {a b : G → ℂ} (hab : Admissible a b) (w : Reduction G κ ι)
    (hk : 0 < Fintype.card ι) {h : ℝ} (hh : 0 < h)
    (h0 : ∀ i, |w.projection i (corr a b (w.shift i))| ≤
      h^2 / (1024 * Fintype.card G * Fintype.card ι))
    (C : Matrix ι κ ℝ) (T : Matrix ι ι ℝ)
    (hT : ∀ i, ∑ j, |gramError (h^2) C T i j| ≤ h^2/32)
    (hCJ : (∑ i, ∑ j, (C i j - w.jacobian (Sum.elim a b) i j)^2) ≤ h^2/4096) :
    ∃ x, ‖x‖ ≤ h / (128 * Fintype.card G * Real.sqrt (Fintype.card ι)) ∧
      w.residual (Sum.elim a b) x = 0 := by
  have hlow := jacobian_lower (sq_nonneg h) _ C T hT hCJ
  simp only [Reduction.jacobian, LinearEquiv.apply_symm_apply, Real.sqrt_sq hh.le] at hlow
  obtain ⟨P,hi,hp,_⟩ := right_inverse _ hh hlow
  let s : ℝ := h^2 / (Fintype.card G * Real.sqrt (Fintype.card ι))
  have hk' : 0 < (Fintype.card ι : ℝ) := by exact_mod_cast hk
  have hd : 0 < (Fintype.card G : ℝ) := by positivity
  have hs : 0 < s := by unfold s; positivity
  let z := Sum.elim a b
  have hF : ‖w.residual z (P 0)‖ ≤ s / 1024 := by
    rw [show s / 1024 = Real.sqrt (Fintype.card ι) *
        (h^2 / (1024 * Fintype.card G * Fintype.card ι)) by
          unfold s
          field_simp
          rw [Real.sq_sqrt hk'.le]]
    apply uniform_bound (by positivity) (by positivity) (Real.sq_sqrt hk'.le).symm.le
    intro i
    have he (t : G) : R z (perm t) 0 = corr a b t := by
      rw [← phase_corr]
      simp [phaseA, phaseB, corr]
    simpa only [Reduction.residual, map_zero, PiLp.toLp_apply, he] using h0 i
  have hsec (x y : Vec ι) :
      ‖w.residual z (P x) - w.residual z (P y) - (x-y)‖ ≤
        (64 / s) * (‖x‖ + ‖y‖) * ‖x-y‖ := by
    have hx := w.secant (Admissible_bound hab) (P x) (P y)
    change ∀ x, w.linearPart (Sum.elim a b) (P x) = x at hi
    rw [← map_sub, hi] at hx
    refine hx.trans ?_
    calc
      _ ≤ 16 * Fintype.card G * Real.sqrt (Fintype.card ι) *
          ((2/h)*‖x‖ + (2/h)*‖y‖) * ((2/h)*‖x-y‖) := by
        gcongr <;> apply hp
      _ = _ := by unfold s; field_simp; ring
  obtain ⟨x,hx,hzero⟩ := zero_of_scaled_secant (fun x => w.residual z (P x)) hs hF hsec
  refine ⟨P x,(hp x).trans ?_,hzero⟩
  apply (mul_le_mul_of_nonneg_left hx (show 0 ≤ 2/h by positivity)).trans
  exact le_of_eq (by unfold s; field_simp; ring)

/-- The sufficient criterion with a Frobenius error bound. Only the
deformations admitted by the chosen expansion need to be separated. -/
theorem frame_of_reduced_gram_certificate {a b : G → ℂ} (hab : Admissible a b)
    (w : Reduction G κ ι) (hsep : w.Separates a b)
    (hk : 0 < Fintype.card ι) {h : ℝ} (hh : 0 < h)
    (h0 : ∀ i, |w.projection i (corr a b (w.shift i))| ≤
      h^2 / (1024 * Fintype.card G * Fintype.card ι))
    (C : Matrix ι κ ℝ) (T : Matrix ι ι ℝ)
    (hT : ∀ i, ∑ j, |gramError (h^2) C T i j| ≤ h^2/32)
    (hCJ : (∑ i, ∑ j, (C i j - w.jacobian (Sum.elim a b) i j)^2) ≤ h^2/4096) :
    ExistsETF (Fintype.card G) := by
  obtain ⟨_,_,hx⟩ := zero_of_reduced_gram hab w hk hh h0 C T hT hCJ
  exact w.frame_of_zero hab hsep hx

/-- The pointwise grid criterion at singular value scale h. -/
theorem frame_of_reduced_grid {a b : G → ℂ} (hab : Admissible a b)
    (w : Reduction G κ ι) (hsep : w.Separates a b)
    (hk : 0 < Fintype.card ι) {h : ℝ} (hh : 0 < h)
    (h0 : ∀ i, |w.projection i (corr a b (w.shift i))| ≤
      h^2 / (1024 * Fintype.card G * Fintype.card ι))
    (C : Matrix ι κ ℝ) (T : Matrix ι ι ℝ)
    (hT : ∀ i, ∑ j, |gramError (h^2) C T i j| ≤ h^2/32)
    (S : ℝ) (hS : 0 < S)
    (hn : 4096 * (Fintype.card ι : ℝ) * Fintype.card κ ≤ h^2 * S^2)
    (hCJ : ∀ i j, |C i j - w.linearPart (Sum.elim a b) (EuclideanSpace.single j 1) i|
      ≤ 1/S) : ExistsETF (Fintype.card G) := by
  apply frame_of_reduced_gram_certificate hab w hsep hk hh h0 C T hT
  calc
    _ ≤ ∑ _i : ι, ∑ _j : κ, (1/S)^2 := by
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      rw [Reduction.jacobian_entry, ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hCJ i j) _
    _ ≤ _ := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      field_simp
      linarith

#print axioms Reduction.secant
#print axioms zero_of_reduced_gram
#print axioms frame_of_reduced_gram_certificate
#print axioms frame_of_reduced_grid
end FR09.Cert
