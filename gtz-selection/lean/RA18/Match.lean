module
public import RA18.Elementary
public import TauCeti.AlgebraicTopology.Singular.BrouwerFixedPoint
@[expose] public section
/-! A sign-preserving intersection via Brouwer's theorem on a closed ball. -/
open Finset Metric
noncomputable section
namespace RA18
variable {ι : Type} [Fintype ι] {E F : Space ι}

lemma Pool.signs (P : Pool E) (x : ι → ℝ) (i : ι) :
    (0 ≤ x i → 0 ≤ P.phi x i) ∧ (x i ≤ 0 → P.phi x i ≤ 0) := by
  constructor
  · intro h
    rcases h.eq_or_lt with h|h
    · rw [P.phi_zero x h.symm]
    rw [P.pos_sign x h]; exact P.mnn x i
  · intro h
    rw [P.neg_sign x h]; exact neg_nonpos.mpr (P.mnn x i)

lemma ordered_signs {a b c d t : ℝ} (ht : 0 < t)
    (ha : (0 ≤ a → 0 ≤ c) ∧ (a ≤ 0 → c ≤ 0))
    (hb : (0 ≤ b → 0 ≤ d) ∧ (b ≤ 0 → d ≤ 0))
    (he : a - b = t * (d - c)) : a = b ∨ 0 < a*b := by
  rcases lt_trichotomy a 0 with h|h|h <;> rcases lt_trichotomy b 0 with g|g|g
  · exact Or.inr (mul_pos_of_neg_of_neg h g)
  · have := mul_nonneg ht.le (sub_nonneg.mpr ((ha.2 h.le).trans (hb.1 g.ge))); linarith
  · have := mul_nonneg ht.le (sub_nonneg.mpr ((ha.2 h.le).trans (hb.1 g.le))); linarith
  · have := mul_nonpos_of_nonneg_of_nonpos ht.le
      (sub_nonpos.mpr ((hb.2 g.le).trans (ha.1 h.ge))); linarith
  · exact Or.inl (h.trans g.symm)
  · have := mul_nonneg ht.le (sub_nonneg.mpr ((ha.2 h.le).trans (hb.1 g.le))); linarith
  · have := mul_nonpos_of_nonneg_of_nonpos ht.le
      (sub_nonpos.mpr ((hb.2 g.le).trans (ha.1 h.le))); linarith
  · have := mul_nonpos_of_nonneg_of_nonpos ht.le
      (sub_nonpos.mpr ((hb.2 g.le).trans (ha.1 h.le))); linarith
  · exact Or.inr (mul_pos h g)

lemma boundary (P : Pool E) (Q : Pool F) {x y : ι → ℝ} {t : ℝ} (ht : 0 < t)
    (he : x-y = t • (Q.phi y - P.phi x)) (hne : x-y ≠ 0) : 0 < x ⬝ᵥ y := by
  have h (i) := ordered_signs ht (P.signs x i) (Q.signs y i) (congrFun he i)
  obtain ⟨i,hi⟩ := has_coord hne
  change x i - y i ≠ 0 at hi
  refine sum_pos' (fun j _ => ?_) ⟨i,mem_univ _,(h i).resolve_left (sub_ne_zero.mp hi)⟩
  rcases h j with g|g
  · rw [g]; exact mul_self_nonneg _
  · exact g.le

lemma zero_on_ball {T : (ι → ℝ) → (ι → ℝ)} (hc : Continuous T)
    (hb : ∀ x, ‖x‖ = 1 → ∀ t : ℝ, 0 < t → x ≠ t • T x) :
    ∃ x, T x = 0 := by
  by_contra! h
  let R := fun x => ‖T x‖⁻¹ • T x
  have hn (x) : 0 < ‖T x‖ := norm_pos_iff.mpr (h x)
  have hr (x) : ‖R x‖ = 1 := by
    unfold R
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (hn x)),
      inv_mul_cancel₀ (hn x).ne']
  have hR : Continuous R := (hc.norm.inv₀ (fun x => (hn x).ne')).smul hc
  have hm : Set.MapsTo R (closedBall (0 : ι → ℝ) 1) (closedBall (0 : ι → ℝ) 1) := by
    intro x _
    simpa only [mem_closedBall,dist_zero_right] using (hr x).le
  obtain ⟨x,_,hx⟩ := TauCeti.brouwerFixedPoint_compactConvex_continuousOn
    (isCompact_closedBall 0 1) (convex_closedBall 0 1) (nonempty_closedBall.mpr zero_le_one)
    hR.continuousOn hm
  change R x = x at hx
  have he : ‖x‖ = 1 := (congrArg norm hx).symm.trans (hr x)
  exact hb x he _ (inv_pos.mpr (hn x)) hx.symm

/-- The two spaces contain orthogonal complementary summands and a common vector. -/
structure Split (E F : Space ι) where
  L : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)
  left : ∀ x, L x ∈ E
  right : ∀ x, L x - x ∈ F
  orth : ∀ x, L x ⬝ᵥ (L x - x) = 0
  a : ι → ℝ
  aE : a ∈ E
  aF : a ∈ F
  ne : a ≠ 0

theorem match_pools (s : Split E F) (P : Pool E) (Q : Pool F) :
    ∃ x ∈ E, ∃ y ∈ F, x ≠ 0 ∧ y ≠ 0 ∧ P.phi x = Q.phi y := by
  let A := fun z => s.L z + (1-‖z‖) • s.a
  let B := fun z => s.L z - z + (1-‖z‖) • s.a
  have ha z : A z ∈ E := E.add_mem (s.left z) (E.smul_mem _ s.aE)
  have hb z : B z ∈ F := F.add_mem (s.right z) (F.smul_mem _ s.aF)
  have hl := s.L.continuous_of_finiteDimensional
  have hA : Continuous A := hl.add ((continuous_const.sub continuous_id.norm).smul continuous_const)
  have hB : Continuous B :=
    (hl.sub continuous_id).add ((continuous_const.sub continuous_id.norm).smul continuous_const)
  have eq (z) : A z - B z = z := by unfold A B; abel
  have hf (z) (hz : ‖z‖ = 1) (t : ℝ) (ht : 0 < t) :
      z ≠ t • (Q.phi (B z) - P.phi (A z)) := by
    intro he
    have hn : A z - B z ≠ 0 := by rw [eq]; exact norm_ne_zero_iff.mp (by rw [hz]; norm_num)
    have h := boundary P Q ht ((eq z).trans he) hn
    simp [A,B,hz,s.orth] at h
  obtain ⟨z,hz⟩ := zero_on_ball ((Q.cont.comp hB).sub (P.cont.comp hA)) hf
  have hmatch : P.phi (A z) = Q.phi (B z) := (sub_eq_zero.mp hz).symm
  have no (S : Space ι) (R : Pool S) : R.phi 0 = 0 := funext fun i => R.phi_zero 0 rfl
  have hna : A z ≠ 0 := by
    intro he
    rw [he,no] at hmatch
    have hnb : B z = 0 := Classical.byContradiction fun hn => Q.nonzero (hb z) hn hmatch.symm
    have hz0 := eq z
    rw [he,hnb,sub_zero] at hz0
    exact s.ne (by simpa [A,← hz0] using he)
  have hnb : B z ≠ 0 := fun h => P.nonzero (ha z) hna (hmatch.trans (by rw [h,no]))
  exact ⟨A z,ha z,B z,hb z,hna,hnb,hmatch⟩

end RA18
