module
public import RA18.Pivot
@[expose] public section

/-! A uniform correlation estimate with quantitative coordinate lifts. -/
open Finset Module
noncomputable section
namespace RA18
variable {ι : Type} [Fintype ι] {E F : Space ι} {u v : ι → ℝ} {t e : ℝ}

lemma cs_energy (u v : ι → ℝ) : (u ⬝ᵥ v)^2 ≤ energy u * energy v :=
  sum_mul_sq_le_sq_mul_sq _ _ _

lemma clip_est (ht : 0 ≤ t) (u : ι → ℝ) :
    energy (clip t u) ≤ energy u ∧
    energy (u-clip t u) = energy u - energy (clip t u) ∧
    energy (u-clip t u) ≤ ((Fintype.card ι:ℝ)*t)*energy u := by
  have h (i : ι) : (u i - clip t u i)^2 ≤ t*energy u := by
    unfold clip
    split
    · simpa using mul_nonneg ht (en_nn u)
    · simpa using (show ¬ t * energy u < (u i)^2 by assumption)
  have hh : energy (u-clip t u) = energy u - energy (clip t u) := by
    rw [energy,energy,energy,← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    simp only [Pi.sub_apply,clip]
    split <;> simp
  refine ⟨sub_nonneg.mp (hh ▸ en_nn (u-clip t u)),hh,?_⟩
  simpa [mul_assoc,energy,Pi.sub_apply] using sum_le_sum (s := univ) (fun i _ => h i)

lemma clip_nonzero (ht : 0 ≤ t) (hm : (Fintype.card ι:ℝ)*t < 1) (hn : u ≠ 0) :
    clip t u ≠ 0 := by
  obtain ⟨i,hi⟩ := bright hm hn
  intro e
  have hz : u i = 0 := by simpa [clip,hi] using congrFun e i
  exact (mul_nonneg ht (en_nn u)).not_gt (by simpa [hz] using hi)

lemma clip_pair_error (ht : 0 ≤ t) (u v : ι → ℝ) :
    (clip t u ⬝ᵥ clip t v - u ⬝ᵥ v)^2 ≤
      4*((Fintype.card ι:ℝ)*t)*(energy u * energy v) := by
  obtain ⟨hu,_,h⟩ := clip_est ht u
  obtain ⟨_,_,g⟩ := clip_est ht v
  have h1 := (cs_energy (u-clip t u) v).trans (mul_le_mul_of_nonneg_right h (en_nn _))
  have h2 := (cs_energy (clip t u) (v-clip t v)).trans (mul_le_mul hu g
    (en_nn _) (en_nn _))
  rw [sub_dotProduct] at h1
  rw [dotProduct_sub] at h2
  nlinarith only [h1,h2,sq_nonneg (u ⬝ᵥ v - 2 * (clip t u ⬝ᵥ v) + clip t u ⬝ᵥ clip t v)]

lemma clip_pair_energy (ht : 0 ≤ t) (u v : ι → ℝ) :
    (1-2*((Fintype.card ι:ℝ)*t))*(energy u * energy v) ≤
      energy (clip t u) * energy (clip t v) := by
  obtain ⟨hu,he,h⟩ := clip_est ht u
  obtain ⟨hv,ge,g⟩ := clip_est ht v
  rw [he] at h
  rw [ge] at g
  nlinarith only [mul_le_mul_of_nonneg_right h (en_nn v),
    mul_le_mul_of_nonneg_left g (en_nn u),
    mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hv)]

lemma restore_corr {A m p q : ℝ} (hm : 1 ≤ m) (hA : 0 ≤ A)
    (he : 0 < e) (he' : e ≤ 1) (ht : 0 ≤ t) (hsm : 64*m^2*t ≤ e^2)
    (h1 : (1-2*(m*t))*A ≤ m*p^2) (h2 : (p-q)^2 ≤ 4*(m*t)*A) :
    A ≤ (1+2*e)*m*q^2 := by
  have h3 : e * m * p^2 ≤ (1+e)*e*m*q^2+(1+e)*m*(p-q)^2 := by
    nlinarith only [mul_nonneg (show 0 ≤ m by linarith) (sq_nonneg (p-q-e*q))]
  have hs : 2*e*(m*t) + (1+e)*m*(4*(m*t)) ≤ e^2/4 := by
    have h0 := mul_nonneg (sub_nonneg.mpr hm) (show 0 ≤ m*t by nlinarith)
    nlinarith only [hsm,h0,mul_nonneg (sub_nonneg.mpr he') (show 0 ≤ m*t by nlinarith),
      mul_nonneg (sub_nonneg.mpr he') (mul_nonneg (sq_nonneg m) ht),
      mul_nonneg (sq_nonneg m) ht]
  have f : (1-e/4)*A ≤ (1+e)*m*q^2 := by
    apply le_of_mul_le_mul_left _ he
    linarith only [h3,mul_le_mul_of_nonneg_left h1 he.le,
      mul_le_mul_of_nonneg_left h2 (show 0 ≤ (1+e)*m by nlinarith),
      mul_le_mul_of_nonneg_right hs hA]
  apply le_of_mul_le_mul_left _ (show 0 < 1-e/4 by linarith)
  have h4 : 1+e ≤ (1-e/4)*(1+2*e) := by nlinarith
  linarith only [f,mul_le_mul_of_nonneg_right h4
    (mul_nonneg (show 0 ≤ m by linarith) (sq_nonneg q))]

theorem robust_correlation (s : Split E F) (he : 0 < e) (he' : e ≤ 1)
    (ht : 0 < t) (hsm : 64*(Fintype.card ι:ℝ)^2*t ≤ e^2) :
    ∃ u v S Z, Pivot E t u S ∧ Pivot F t v Z ∧
      energy u * energy v ≤ (1+2*e)*(Fintype.card ι:ℝ) * (u ⬝ᵥ v)^2 := by
  have hcard : 1 ≤ (Fintype.card ι:ℝ) := by
    obtain ⟨i,_⟩ := has_coord s.ne
    have : Nonempty ι := ⟨i⟩
    exact_mod_cast Fintype.card_pos
  have ht₁ : (Fintype.card ι:ℝ)*t < 1 := by
    nlinarith [mul_le_mul_of_nonneg_right (show (Fintype.card ι:ℝ) ≤ (Fintype.card ι:ℝ)^2
      by nlinarith) ht.le]
  have ht₂ : t ≤ 1 := by nlinarith
  let J (A : Space ι) (w : ι → ℝ) := ∃ u S, Pivot A t u S ∧ clip t u = w
  have aux (A : Space ι) : ∃ P : Pool A, ∀ u ∈ P.vecs, J A u := by
    apply pool_of_cover
    · rintro _ ⟨u,S,h,rfl⟩
      exact clip_nonzero ht.le ht₁ h.ne
    intro x hx hn
    obtain ⟨u,S,h,hf⟩ := stable_ray ht ht₂ ht₁ hx hn
    exact ⟨_,⟨u,S,h,rfl⟩,hf⟩
  obtain ⟨P,hP⟩ := aux E
  obtain ⟨Q,hQ⟩ := aux F
  obtain ⟨x,hx,y,hy,_,h⟩ := pool_correlation s P Q
  obtain ⟨u,S,hu,rfl⟩ := hP _ hx
  obtain ⟨v,Z,hv,rfl⟩ := hQ _ hy
  exact ⟨u,v,S,Z,hu,hv,restore_corr hcard (mul_nonneg (en_nn _) (en_nn _))
    he he' ht.le hsm ((clip_pair_energy ht.le u v).trans h) (clip_pair_error ht.le u v)⟩

end RA18
