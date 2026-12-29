import RA17.Cells

noncomputable section
namespace RA17.Cells
open Polynomial Finset TauCeti

/- Adapted from RA18.Height in this workspace (gtz-selection/lean/RA18/Height.lean).
   Repeated initial zero coefficients are allowed. -/
def weight (p : Polynomial ℤ) : ℕ :=
  ∑ i ∈ p.support, (p.coeff i).natAbs

/-- A positive root in the unit interval is separated from zero by the reciprocal
of the coefficient sum. This also handles polynomials vanishing at zero. -/
theorem root_bound {x : ℝ} (hx : 0 < x) (hx1 : x ≤ 1)
    {p : Polynomial ℤ} (hp : p ≠ 0)
    (he : p.eval₂ (Int.castRingHom ℝ) x = 0) :
    1 ≤ x * (weight p : ℝ) := by
  have hn : p.support.Nonempty := Polynomial.support_nonempty.mpr hp
  let k := p.support.min' hn
  have hk : k ∈ p.support := min'_mem _ _
  have hc : 1 ≤ |(p.coeff k : ℝ)| := by
    exact_mod_cast Int.one_le_abs (Polynomial.mem_support_iff.mp hk)
  have hcancel :
      -(p.coeff k : ℝ) * x ^ k =
        ∑ i ∈ p.support.erase k, (p.coeff i : ℝ) * x ^ i := by
    rw [eval₂_eq_sum,Polynomial.sum_def] at he
    change ∑ i ∈ p.support, (p.coeff i : ℝ) * x ^ i = 0 at he
    rw [← add_sum_erase _ _ hk] at he
    rw [neg_mul]
    exact neg_eq_of_add_eq_zero_right he
  apply le_of_mul_le_mul_right _ (pow_pos hx k)
  calc
    _ ≤ |(p.coeff k : ℝ)| * x ^ k := mul_le_mul_of_nonneg_right hc (pow_pos hx _).le
    _ = |-(p.coeff k : ℝ) * x ^ k| := by rw [abs_mul,abs_neg,abs_of_pos (pow_pos hx _)]
    _ ≤ ∑ i ∈ p.support.erase k, |(p.coeff i : ℝ) * x ^ i| := by
      rw [hcancel]
      exact abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ p.support.erase k, |(p.coeff i : ℝ)| * x ^ (k+1) := by
      refine sum_le_sum fun i hi => ?_
      obtain ⟨hne,hm⟩ := mem_erase.mp hi
      have hk' : k < i := lt_of_le_of_ne (min'_le _ _ hm) (Ne.symm hne)
      rw [abs_mul,abs_of_pos (pow_pos hx _)]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hx.le hx1 hk') (abs_nonneg _)
    _ ≤ ∑ i ∈ p.support, |(p.coeff i : ℝ)| * x ^ (k+1) :=
      sum_le_sum_of_subset_of_nonneg (erase_subset _ _) (fun i _ _ => by positivity)
    _ = x * (weight p : ℝ) * x ^ k := by
      rw [← sum_mul,pow_succ,weight]
      have hcast (z : ℤ) : (z.natAbs : ℝ) = |(z : ℝ)| := by
        rw [← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs]
      simp only [Nat.cast_sum,hcast]
      ring


variable {D H : ℕ}

def uni : MvPolynomial (Fin 1) ℤ →+* ℤ[X] :=
  MvPolynomial.eval₂Hom C (fun _ => X)

lemma uni_spec {p : MvPolynomial (Fin 1) ℤ} (h : Budget D H p) :
    (uni p).natDegree ≤ D ∧ ∀ i, ((uni p).coeff i).natAbs ≤ H := by
  induction h with
  | zero => simp
  | one =>
    rw [map_one]
    refine ⟨by simp, fun i => ?_⟩
    rw [coeff_one]; split <;> simp
  | neg h ih =>
    rw [map_neg, natDegree_neg]
    exact ⟨ih.1, fun i => by rw [coeff_neg, Int.natAbs_neg]; exact ih.2 i⟩
  | add h k ih ik =>
    rw [map_add]
    exact ⟨natDegree_add_le _ _ |>.trans (max_le ih.1 ik.1), fun i => by
      rw [coeff_add]; exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add (ih.2 _) (ik.2 _))⟩
  | varMul i h ih =>
    rw [map_mul, show uni (MvPolynomial.X i) = X from MvPolynomial.eval₂Hom_X' ..]
    refine ⟨natDegree_mul_le.trans ?_, ?_⟩
    · rw [natDegree_X, Nat.add_comm]; exact Nat.succ_le_succ ih.1
    · intro j
      cases j with
      | zero => simp
      | succ j => rw [coeff_X_mul]; exact ih.2 j
  | mono _ a b ih => exact ⟨ih.1.trans a, fun i => (ih.2 i).trans b⟩

lemma uni_eval (p : MvPolynomial (Fin 1) ℤ) (x : ℝ) :
    (uni p).eval₂ (Int.castRingHom ℝ) x =
    MvPolynomial.eval₂ (Int.castRingHom ℝ) (fun _ => x) p := by
  have he : (eval₂RingHom (Int.castRingHom ℝ) x).comp uni =
      MvPolynomial.eval₂Hom (Int.castRingHom ℝ) (fun _ : Fin 1 => x) := by
    ext i <;> simp [uni]
  exact DFunLike.congr_fun he p

lemma weight_bound {p : MvPolynomial (Fin 1) ℤ} (h : Budget D H p) :
    weight (uni p) ≤ (D+1)*H := by
  have hs : (uni p).support ⊆ range (D+1) := by
    intro i hi
    exact mem_range.mpr (Nat.lt_succ_of_le ((le_natDegree_of_ne_zero
      (Polynomial.mem_support_iff.mp hi)).trans (uni_spec h).1))
  exact (sum_le_card_nsmul _ _ _ (fun i _ => (uni_spec h).2 i)).trans
    (Nat.mul_le_mul_right H (by simpa using card_le_card hs))

def radiusDen (D H : ℕ) := (D+1)*H+2

theorem small_interval {P : Family 1} {p : Vec 1 → Prop} (h : Tracks P p)
    (hb : ∀ f ∈ P, Budget D H f)
    {x : ℝ} (hx : 0 < x) (hx' : x ≤ (radiusDen D H : ℝ)⁻¹)
    (hp : p (fun _ => x)) : p (fun _ => (radiusDen D H : ℝ)⁻¹) := by
  let N := radiusDen D H
  have hn : (1:ℝ) ≤ N := by exact_mod_cast show 1 ≤ N by unfold N radiusDen; omega
  have hn0 : (0:ℝ) < N := zero_lt_one.trans_le hn
  let I := Set.Ioc (0:ℝ) (N:ℝ)⁻¹
  let f : ℝ → Vec 1 := fun t _ => t
  have hi : IsConnected I := ⟨⟨x,hx,hx'⟩, isPreconnected_Ioc⟩
  refine h (f '' I) (hi.image f (by unfold f; fun_prop)) ?_
    _ (Set.mem_image_of_mem f (show x ∈ I from ⟨hx,hx'⟩))
    _ (Set.mem_image_of_mem f (show (N:ℝ)⁻¹ ∈ I from ⟨inv_pos.mpr hn0,le_rfl⟩)) hp
  intro q hq
  rw [signInvariant_image]
  change SignInvariant (fun t : ℝ => MvPolynomial.eval₂ (Int.castRingHom ℝ) (fun _ => t) q) I
  simp_rw [← uni_eval]
  by_cases h0 : uni q = 0
  · simp [h0, SignInvariant]
  apply hi.isPreconnected.signInvariant
  · simp_rw [← eval_map]
    exact Polynomial.continuous _ |>.continuousOn
  · rintro t ⟨ht,ht'⟩ he
    have hv := root_bound ht (ht'.trans (inv_le_one_of_one_le₀ hn)) h0 he
    have hw : (weight (uni q) : ℝ) < (N:ℝ) := by
      exact_mod_cast show weight (uni q) < N from
        (weight_bound (hb q hq)).trans_lt (by unfold N radiusDen; omega)
    exact (not_lt.mpr hv) ((mul_le_mul_of_nonneg_right ht' (Nat.cast_nonneg _)).trans_lt
      ((inv_mul_lt_iff₀ hn0).mpr (by simpa using hw)))

#print axioms small_interval
end RA17.Cells
