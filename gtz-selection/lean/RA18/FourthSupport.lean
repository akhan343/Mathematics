module
public import RA18.SpectrumSum
@[expose] public section
/-! The rank-three base with the exact mass of a support.
Discard zero rows before normalizing the distribution for the moment proof. -/
noncomputable section
open Matrix Finset
namespace RA18.Volume
open RA18.Fourth

private lemma tri_scale_all (X Y Z : Op) (s t u : ℝ) :
    tri (s • X) (t • Y) (u • Z) = s*t*u * tri X Y Z := by
  simp only [tri,mul_sum,Matrix.smul_apply,smul_eq_mul]
  iterate 6 refine sum_congr rfl fun _ _ => ?_
  ring

lemma objective_mass (X : Op) (C : Fourth.Mat) (x s : ℝ) :
    objective (s • X) (s • C) x = s^3 * objective X C (x*s) := by
  have h₂ := tri_scale_all X X (sqr (flat C)) s s 1
  have h₁ := tri_scale_all X (sqr (flat C)) (sqr (flat C)) s 1 1
  simp only [one_smul,mul_one] at h₂ h₁
  rw [objective_scale]
  simp only [objective,h₂,h₁,tri_scale_all]
  ring

variable {ι : Type}

lemma restrict_full (A : Frame ι 3) (ha : full A) (L : Finset ι)
    (hL : ∀ i, i ∉ L → A i = 0) :
    full (A.submatrix (fun i : L => i.val) id) := by
  intro x y h
  apply ha
  ext i
  by_cases hi : i ∈ L
  · exact congrFun h ⟨i,hi⟩
  simp [mulVec,hL i hi]

lemma support_mass_pos (A : Frame ι 3) (ha : full A) (d : ι → ℝ)
    (hd : ∀ i, 0 < d i) (L : Finset ι) (hL : ∀ i, i ∉ L → A i = 0) :
    0 < ∑ i ∈ L, d i := by
  have hne : L.Nonempty := by
    by_contra h
    have hz (i : ι) : A i = 0 := hL i fun hi => h ⟨i,hi⟩
    have he : (Pi.single 0 (1:ℝ) : Fin 3 → ℝ) = 0 := by
      apply ha
      funext i
      simp [mulVec,hz i]
    simpa using congrFun he 0
  exact sum_pos (fun i _ => hd i) hne

variable [Fintype ι]

lemma sum_restrict (d : ι → ℝ) (L : Finset ι) (s : ℝ) (hs : 0 < s)
    (f g : ι → ℝ) (hf : ∀ i, i ∉ L → f i = 0) :
    ∑ i, d i * f i * g i = s * ∑ i : L, d i.val / s * f i.val * g i.val := by
  have ht : ∑ i, d i * f i * g i = ∑ i ∈ L, d i * f i * g i := by
    symm
    exact sum_subset (subset_univ L) fun i _ hi => by simp [hf i hi]
  rw [ht,← sum_coe_sort,mul_sum]
  exact sum_congr rfl fun i _ => by field_simp

theorem base_support [DecidableEq ι] (law : Laws ι 3) (A : Frame ι 3) (d : ι → ℝ)
    (ha : isotropic A d) (hd : ∀ i, 0 < d i) (L : Finset ι)
    (hL : ∀ i, i ∉ L → A i = 0) (x : ℝ) (hx : 0 ≤ x)
    (hu : x * (∑ i ∈ L, d i) ≤ 7/8) : 0 < poly A d x := by
  let s := ∑ i ∈ L, d i
  let W : Frame L 3 := A.submatrix (fun i : L => i.val) id
  let p : L → ℝ := fun i => d i.val / s
  have hs : 0 < s := support_mass_pos A (iso_full _ _ ha) d hd L hL
  have hp (i : L) : 0 < p i := div_pos (hd _) hs
  have ht : ∑ i, p i = 1 := by
    unfold p
    rw [← sum_div,sum_coe_sort]
    exact div_self hs.ne'
  obtain ⟨B,_,hb⟩ := lewis W (restrict_full A (iso_full _ _ ha) L hL) p hp
  have h := positive (W*B) p hp ht hb (x*s) (mul_nonneg hx hs.le) hu
  have hz (i : ι) (hi : i ∉ L) : (A * B) i = 0 := by
    ext j
    simp [Matrix.mul_apply,show ∀ k, A i k = 0 from fun k => congrFun (hL i hi) k]
  have hT : T (A*B) d = s • T (W*B) p := by
    ext j k
    exact sum_restrict d L s hs (fun i => vv ((A*B) i) j) (fun i => vv ((A*B) i) k)
      (fun i hi => by simp [hz i hi,vv])
  have hR : R (A*B) d = s • R (W*B) p := by
    ext j k
    exact sum_restrict d L s hs (fun i => (A*B) i j) (fun i => (A*B) i k)
      (fun i hi => by simp [hz i hi])
  have h' := mul_pos (pow_pos hs 3) h
  rw [← objective_mass,← hT,← hR,profile_position A d ha,profile_real law A d ha,
    Complex.ofReal_re] at h'
  exact pos_of_mul_pos_right h' (by positivity)

#print axioms base_support
end RA18.Volume
