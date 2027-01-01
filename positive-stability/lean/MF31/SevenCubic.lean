module
public import MF31.SevenAllPairs
public import MF31.Seven
import all MF31.PairPeel
import all MF31.GenBlock
import all MF31.Deletion

/-!
# Stability under a cubic annihilating identity in order seven

The reflected roots on the wrong side have total multiplicity four.
A real cubic therefore has only one nonreal pair available. The other
three roots must all be the remaining real root. Taking real parts in
the two trace formulas avoids choosing an ordering of the conjugates.
-/
@[expose] public section
namespace MF31
open Matrix Polynomial Cube
noncomputable section
namespace SevenCubic

variable {n : ℕ}
local notation "Mat" => Matrix (Fin n) (Fin n) ℝ

private theorem trace_split (A : Mat) (z : Fin n → ℂ)
    (hz : ∀ x : ℂ, aeval x (-A).charpoly = ∏ i, (x - z i)) :
    -A.trace = ∑ i, (z i).re := by
  have he : (-A).charpoly.map (algebraMap ℝ ℂ) = ∏ i, (X - C (z i)) := by
    apply Polynomial.funext
    intro x
    rw [eval_map_algebraMap,hz,eval_prod]
    simp
  have hh : (∏ i, (X - C (z i))).roots = Finset.univ.val.map z := by
    have h := roots_multiset_prod_X_sub_C (Finset.univ.val.map z)
    rw [Multiset.map_map] at h
    exact h
  have ht := Matrix.trace_eq_sum_roots_charpoly ((-A).map (algebraMap ℝ ℂ))
  rw [Matrix.charpoly_map,he,hh] at ht
  have ht' : Complex.ofRealHom ((-A).trace) = ∑ i, z i := by
    rw [Matrix.trace, map_sum]
    exact ht
  rw [Matrix.trace_neg] at ht'
  simpa only [Complex.ofRealHom_eq_coe,Complex.ofReal_re,Complex.re_sum] using
    congrArg Complex.re ht'

private theorem complex_smul (a : ℝ) (A : Mat) :
    Complex.ofRealHom.mapMatrix (a • A) =
      (a:ℂ) • Complex.ofRealHom.mapMatrix A := by
  ext i j
  simp [RingHom.mapMatrix_apply]

private theorem reflected (A : Mat) (a b c : ℝ)
    (hc : A^3 + a • (A^2) + b • A + c • 1 = 0) (z : ℂ)
    (hz : aeval z (-A).charpoly = 0) :
    (-z)^3 + (a:ℂ)*(-z)^2 + (b:ℂ)*(-z) + c = 0 := by
  rw [Deletion.eval_shift, ← Matrix.exists_mulVec_eq_zero_iff] at hz
  obtain ⟨x,hx,he⟩ := hz
  rw [Spectral.shift, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    add_eq_zero_iff_neg_eq, ← neg_smul] at he
  have hh := congrArg (fun X : Mat => Complex.ofRealHom.mapMatrix X) hc
  simp only [map_add,complex_smul,map_pow,map_one,map_zero] at hh
  have hv := congrArg (fun M => M *ᵥ x) hh
  simp only [pow_succ,pow_zero,Matrix.add_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,
    ← Matrix.mulVec_mulVec,he.symm,Matrix.mulVec_smul,smul_smul,Matrix.zero_mulVec] at hv
  apply (smul_eq_zero.mp (show ((-z)^3 + (a:ℂ)*(-z)^2 + (b:ℂ)*(-z) + c) • x = 0 from ?_)).resolve_right hx
  simpa only [pow_succ,pow_zero,one_mul,add_smul,mul_assoc] using hv

private theorem factor (a b c : ℝ) (z : ℂ) (hy : z.im ≠ 0)
    (he : (-z)^3 + (a:ℂ)*(-z)^2 + (b:ℂ)*(-z) + c = 0) :
    b = (z.re^2+z.im^2) - 2*z.re*(2*z.re-a) ∧
    c = -(2*z.re-a)*(z.re^2+z.im^2) := by
  have hi := congrArg Complex.im he
  have hr := congrArg Complex.re he
  simp only [pow_succ,pow_zero,one_mul,Complex.add_im,Complex.add_re,
    Complex.mul_re,Complex.mul_im,Complex.neg_re,Complex.neg_im,Complex.ofReal_re,
    Complex.ofReal_im,Complex.zero_im,Complex.zero_re] at hi hr
  have hb : b = (z.re^2+z.im^2)-2*z.re*(2*z.re-a) := by
    apply mul_right_cancel₀ hy
    linarith only [hi]
  rw [hb] at hr
  exact ⟨hb,by linarith only [hr]⟩

private theorem alternatives (a b c r x y : ℝ) (ha : a = 2*x-r)
    (hb : b = x^2+y^2-2*x*r) (hc : c = -r*(x^2+y^2)) (w : ℂ)
    (he : (-w)^3 + (a:ℂ)*(-w)^2 + (b:ℂ)*(-w) + c = 0) :
    (w.re = -r ∧ (w^2).re = r^2) ∨ (w.re = x ∧ (w^2).re = x^2-y^2) := by
  have hprod : (w+(r:ℂ))*(w-((x:ℂ)+Complex.I*y))*(w-((x:ℂ)-Complex.I*y)) = 0 := by
    rw [ha,hb,hc] at he
    push_cast at he
    linear_combination -he - (w+r)*y^2*Complex.I_sq
  rcases mul_eq_zero.mp hprod with h|h
  · rcases mul_eq_zero.mp h with h|h
    · rw [eq_neg_of_add_eq_zero_left h]
      left
      simp [sq,Complex.mul_re]
    rw [sub_eq_zero.mp h]
    right
    simp [sq,Complex.mul_re]
  rw [sub_eq_zero.mp h]
  right
  simp [sq,Complex.mul_re]

private theorem normalized (A : Mat) (r x t : ℝ) (ht : 0 < t)
    (hc : A^3 + (2*x-r) • A^2 + (t^2-2*x*r) • A + (-r*t^2) • 1 = 0) :
    (t⁻¹ • A - (r/t) • 1) *
      ((t⁻¹ • A)*(t⁻¹ • A) + (2*x/t) • (t⁻¹ • A) + 1) = 0 := by
  simp only [Matrix.sub_mul,Matrix.mul_add,Matrix.smul_mul,Matrix.mul_smul,
    one_mul,mul_one,smul_smul,← Matrix.mul_assoc]
  ext i j
  have hi := congrArg (fun X : Mat => X i j) hc
  simp only [pow_succ,pow_zero,one_mul,Matrix.add_apply,Matrix.sub_apply,
    Matrix.smul_apply,smul_eq_mul,Matrix.zero_apply] at hi ⊢
  field_simp
  linarith only [hi]

private theorem pscale {A : Mat} (h : IsP A) {t : ℝ} (ht : 0 < t) : IsP (t • A) := by
  intro S hs
  have hp := h S hs
  rw [Matrix.principalMinor_def] at hp ⊢
  change 0 < (t • A.submatrix (Subtype.val : S → Fin n) Subtype.val).det
  rw [Matrix.det_smul]
  exact mul_pos (pow_pos ht _) hp

private theorem scale {A : Mat} (h : IsP2 A) {t : ℝ} (ht : 0 < t) :
    IsP2 (t • A) := by
  refine ⟨pscale h.1 ht,?_⟩
  rw [Matrix.smul_mul,Matrix.mul_smul]
  exact pscale (pscale h.2 ht) ht

private theorem split_moments (A : Matrix (Fin 7) (Fin 7) ℝ)
    (r x y : ℝ) (hx : 0 < x) (hc : badCount A = 4)
    (he : ∀ z : ℂ, aeval z (-A).charpoly = 0 →
      (z.re = -r ∧ (z^2).re = r^2) ∨ (z.re = x ∧ (z^2).re = x^2-y^2)) :
    0 < r ∧ A.trace = 3*r-4*x ∧ (A*A).trace = 3*r^2+4*(x^2-y^2) := by
  obtain ⟨v,hv⟩ := Angular.matrix_split A
  let S := Finset.univ.filter (fun i => 0 ≤ (v i).re)
  have hs : S.card = 4 := (badCount_eq A v hv).symm.trans hc
  have ht : Sᶜ.card = 3 := by rw [Finset.card_compl,Fintype.card_fin,hs]
  have hi (i : Fin 7) := he (v i) (by
    rw [hv]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _))
  have hn (i : Fin 7) (h : i ∈ Sᶜ) : (v i).re < 0 := by simpa [S] using h
  have hr : 0 < r := by
    obtain ⟨i,hh⟩ := Finset.card_pos.mp (show 0 < Sᶜ.card by omega)
    have hneg := hn i hh
    rcases hi i with h|h <;> linarith
  have hbad (i : Fin 7) (h : i ∈ S) : (v i).re = x ∧ ((v i)^2).re = x^2-y^2 := by
    have hge : 0 ≤ (v i).re := (Finset.mem_filter.mp h).2
    exact (hi i).resolve_left (fun he => by linarith)
  have hgood (i : Fin 7) (h : i ∈ Sᶜ) : (v i).re = -r ∧ ((v i)^2).re = r^2 :=
    (hi i).resolve_right (fun he => by linarith [hn i h])
  have hsum := trace_split A v hv
  have hsum' := trace_split (A*A) (fun i => -(v i)^2) (Angular.square_split A v hv)
  rw [← Finset.sum_add_sum_compl S,Finset.sum_congr (g := fun _ => x) rfl
    (fun i hi => (hbad i hi).1),Finset.sum_congr (g := fun _ => -r) rfl
    (fun i hi => (hgood i hi).1),Finset.sum_const,Finset.sum_const,hs,ht] at hsum
  simp only [Complex.neg_re,Finset.sum_neg_distrib,neg_inj] at hsum'
  rw [← Finset.sum_add_sum_compl S,Finset.sum_congr (g := fun _ => x^2-y^2) rfl
    (fun i hi => (hbad i hi).2),Finset.sum_congr (g := fun _ => r^2) rfl
    (fun i hi => (hgood i hi).2),Finset.sum_const,Finset.sum_const,hs,ht] at hsum'
  norm_num at hsum hsum'
  exact ⟨hr,by linarith,by linarith⟩

end SevenCubic

open SevenCubic

/-- Stability in order seven when a monic real cubic annihilates the
matrix. No spectral multiplicities or diagonalizability are assumed. -/
theorem stable_seven_cubic (A : Matrix (Fin 7) (Fin 7) ℝ) (h : IsP2 A)
    (a b c : ℝ) (hc : A^3 + a • A^2 + b • A + c • 1 = 0) : Stable A := by
  by_contra hu
  have hn := (seven_constraints A h hu).1
  obtain ⟨z,hz,hz'⟩ := Cube.root_of_pos A (by omega)
  obtain ⟨hx,hy⟩ := Cube.Block.off_cut A h z hz hz'
  obtain ⟨hb,hd⟩ := SevenCubic.factor a b c z hy (reflected A a b c hc z hz')
  let r := 2*z.re - a
  have ha : a = 2*z.re - r := by unfold r; ring
  obtain ⟨hr,ht,ht'⟩ := split_moments A r z.re z.im hx hn
    (fun w hw => alternatives a b c r z.re z.im ha hb hd w (reflected A a b c hc w hw))
  let t := Real.sqrt (z.re^2+z.im^2)
  have hty : t^2 = z.re^2+z.im^2 := Real.sq_sqrt (by positivity)
  have hpos : 0 < t := Real.sqrt_pos_of_pos (by positivity)
  have hl : z.re < t := by nlinarith [sq_pos_of_ne_zero hy]
  refine seven_all_repeated (t⁻¹ • A) (scale h (inv_pos.mpr hpos)) (r/t) (2*z.re/t)
    (div_pos hr hpos) (by positivity) ((div_lt_iff₀ hpos).mpr (by linarith)) ?_ ?_ ?_
  · apply normalized A r z.re t hpos
    rw [hty,← ha,show z.re^2+z.im^2-2*z.re*r = b from hb.symm,
      show -r*(z.re^2+z.im^2) = c from hd.symm]
    exact hc
  · rw [trace_smul,ht,smul_eq_mul]
    field_simp
    ring
  · rw [Matrix.smul_mul,Matrix.mul_smul,trace_smul,trace_smul,ht',smul_eq_mul,smul_eq_mul]
    field_simp
    linarith only [hty]

end
end MF31

#print axioms MF31.stable_seven_cubic
