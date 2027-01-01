module

public import MF31.PairPeel
import all MF31.RootCount
import all MF31.Deletion

/-! The compact space of ordered root lists over a compact interval
projects by a quotient map. A discrete sign count descends continuously. -/

@[expose] public section
namespace MF31.Deletion
open Matrix Polynomial Set Topology FOWTCert
noncomputable section

def countRight (p : ℝ[X]) : ℕ :=
  ((p.map (algebraMap ℝ ℂ)).roots.filter (fun z => 0 ≤ z.re)).card

variable {n : ℕ}
theorem count_eq (p : ℝ[X]) (v : Fin n → ℂ)
    (hv : ∀ z : ℂ, aeval z p = ∏ i, (z - v i)) :
    countRight p = (Finset.univ.filter (fun i => 0 ≤ (v i).re)).card := by
  have he : p.map (algebraMap ℝ ℂ) = ∏ i, (X - C (v i)) := by
    apply Polynomial.funext
    intro z
    rw [eval_map_algebraMap,hv,eval_prod]
    simp
  have hh : (∏ i, (X - C (v i))).roots = Finset.univ.val.map v := by
    have h := roots_multiset_prod_X_sub_C (Finset.univ.val.map v)
    rw [Multiset.map_map] at h
    exact h
  rw [countRight, he, hh, Multiset.filter_map, Multiset.card_map]
  rfl

theorem continuous_count {P : ℝ → ℝ[X]} (hm : ∀ t, (P t).Monic)
    (hd : ∀ t, (P t).natDegree = n) (he : ∀ z : ℂ, Continuous fun t => aeval z (P t))
    (R : ℝ) (hR : 0 ≤ R)
    (hb : ∀ t ∈ Icc (0:ℝ) 1, ∀ z : ℂ, aeval z (P t) = 0 → ‖z‖ ≤ R)
    (hn : ∀ t ∈ Icc (0:ℝ) 1, ∀ y : ℝ, aeval (Complex.I*y) (P t) ≠ 0) :
    ContinuousOn (fun t => countRight (P t)) (Icc (0:ℝ) 1) := by
  let D := Icc (0:ℝ) 1
  let S : Set (ℝ × (Fin n → ℂ)) := (D ×ˢ Metric.closedBall 0 R) ∩
    {p | ∀ z : ℂ, aeval z (P p.1) = ∏ i, (z - p.2 i)}
  have hs : IsCompact S := by
    apply (isCompact_Icc.prod (isCompact_closedBall (0:Fin n → ℂ) R)).inter_right
    rw [show {p : ℝ × (Fin n → ℂ) | ∀ z : ℂ, aeval z (P p.1) = ∏ i, (z - p.2 i)} =
      ⋂ z : ℂ, {p : ℝ × (Fin n → ℂ) | aeval z (P p.1) = ∏ i, (z-p.2 i)} by ext; simp]
    apply isClosed_iInter
    intro z
    exact isClosed_eq ((he z).comp continuous_fst) (by fun_prop)
  have := isCompact_iff_compactSpace.mp hs
  let π₀ : S → D := fun p => ⟨p.1.1,p.2.1.1⟩
  have cp : Continuous π₀ := by unfold π₀; fun_prop
  have onto : Function.Surjective π₀ := by
    rintro ⟨t,ht⟩
    let p := (P t).map (algebraMap ℝ ℂ)
    have hp := IsAlgClosed.splits p
    have hn' : p.roots.card = n := by
      rw [← hp.natDegree_eq_card_roots]
      simp [p,hd]
    obtain ⟨v,hv⟩ := Angular.enumerate p.roots n hn'
    have hv' (z : ℂ) : aeval z (P t) = ∏ i,(z - v i) := by
      rw [← eval_map_algebraMap]
      exact (hp.eval_eq_prod_roots_of_monic ((hm t).map _) z).trans (hv z)
    refine ⟨⟨(t,v),⟨⟨ht,?_⟩,hv'⟩⟩,rfl⟩
    rw [Metric.mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg hR]
    intro i
    apply hb t ht
    rw [hv',Finset.prod_eq_zero (Finset.mem_univ i) (by simp)]
  rw [continuousOn_iff_continuous_domRestrict,(cp.isClosedMap.isQuotientMap cp onto).continuous_iff,
    continuous_iff_continuousAt]
  intro x
  let f (i : Fin n) (u : S) := (u.1.2 i).re
  have stable (i : Fin n) : ∀ᶠ u in 𝓝 x, (0 ≤ f i u ↔ 0 ≤ f i x) := by
    have cf : Continuous (f i) := by unfold f; fun_prop
    have hne : f i x ≠ 0 := by
      intro e
      have hz : Complex.I * (x.1.2 i).im = x.1.2 i := by
        change (x.val.2 i).re = 0 at e
        apply Complex.ext <;> simp [e]
      apply hn _ x.2.1.1 (x.1.2 i).im
      rw [hz,x.2.2,Finset.prod_eq_zero (Finset.mem_univ i) (by simp)]
    rcases hne.lt_or_gt with hl|hl
    · filter_upwards [cf.continuousAt.eventually (gt_mem_nhds hl)] with u hu
      exact iff_of_false (not_le.mpr hu) (not_le.mpr hl)
    · filter_upwards [cf.continuousAt.eventually (lt_mem_nhds hl)] with u hu
      exact iff_of_true (le_of_lt hu) hl.le
  apply Filter.EventuallyEq.continuousAt (y:=countRight (P x.1.1))
  filter_upwards [Filter.eventually_all.mpr stable] with u hu
  change countRight (P u.1.1) = countRight (P x.1.1)
  rw [count_eq _ _ u.2.2,count_eq _ _ x.2.2]
  exact congrArg Finset.card (Finset.filter_congr fun i _ => hu i)

theorem count_segment {p q : ℝ[X]} (hp : p.Monic) (hq : q.Monic)
    (dp : p.natDegree = n) (dq : q.natDegree = n)
    (hz : ∀ t ∈ Icc (0 : ℝ) 1, ∀ y : ℝ,
      ((1 : ℂ) - t) * aeval (Complex.I * y) p +
        t * aeval (Complex.I * y) q ≠ 0) :
    countRight p = countRight q := by
  let P : ℝ → ℝ[X] := fun t => C (1 - t) * p + C t * q
  have hcoeff (t : ℝ) (k : ℕ) :
      (P t).coeff k = (1 - t) * p.coeff k + t * q.coeff k := by
    simp only [P, coeff_add, coeff_C_mul]
  have htop (t : ℝ) : (P t).coeff n = 1 := by
    have hp' := hp.coeff_natDegree
    have hq' := hq.coeff_natDegree
    rw [dp] at hp'
    rw [dq] at hq'
    rw [hcoeff, hp', hq']
    ring
  have hdeg (t : ℝ) : (P t).natDegree = n := by
    refine natDegree_eq_of_le_of_coeff_ne_zero ?_ (by rw [htop]; exact one_ne_zero)
    refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
    · exact (natDegree_C_mul_le _ p).trans dp.le
    · exact (natDegree_C_mul_le _ q).trans dq.le
  let M := ∑ k ∈ Finset.range n, (|p.coeff k| + |q.coeff k|)
  have hM : 0 ≤ M := Finset.sum_nonneg fun _ _ => by positivity
  let R := max 1 (1 + (n : ℝ) * M / 1)
  have hb : ∀ t ∈ Icc (0:ℝ) 1, ∀ z : ℂ, aeval z (P t) = 0 → ‖z‖ ≤ R := by
    intro t ht z hroot
    have hl : 1 ≤ |(P t).leadingCoeff| := by
      rw [leadingCoeff, hdeg, htop, abs_one]
    have hM' (k : ℕ) (hk : k < n) : |(P t).coeff k| ≤ M := by
      rcases ht with ⟨ht₀, ht₁⟩
      rw [hcoeff]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg ht₀, abs_of_nonneg (sub_nonneg.mpr ht₁)]
      have hu : |p.coeff k| + |q.coeff k| ≤ M :=
        Finset.single_le_sum (f := fun j => |p.coeff j| + |q.coeff j|)
          (fun _ _ => by positivity) (Finset.mem_range.mpr hk)
      exact (add_le_add
        (mul_le_of_le_one_left (abs_nonneg _) (by linarith))
        (mul_le_of_le_one_left (abs_nonneg _) ht₁)).trans hu
    exact cauchy_root_bound (hdeg t) one_pos hl hM' hM z hroot
  have he (z : ℂ) : Continuous (fun t => aeval z (P t)) := by
    simp only [P,map_add,map_mul,aeval_C,Complex.coe_algebraMap]
    fun_prop
  have hmon (t : ℝ) : (P t).Monic := by
    rw [Monic,leadingCoeff,hdeg,htop]
  have him : ∀ t ∈ Icc (0 : ℝ) 1, ∀ y : ℝ, aeval (Complex.I * y) (P t) ≠ 0 := by
    intro t ht y
    simpa [P, Complex.coe_algebraMap] using hz t ht y
  have hh := continuous_count hmon hdeg he R (by unfold R; positivity) hb him
  have eq := isPreconnected_Icc.constant hh (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
  simpa [P] using eq

theorem count_linear (q : ℝ[X]) (hq : q.Monic) :
    countRight ((X + C (1 : ℝ)) * q) = countRight q := by
  unfold countRight
  rw [Polynomial.map_mul,Polynomial.roots_mul (mul_ne_zero
    ((monic_X_add_C (1:ℝ)).map (algebraMap ℝ ℂ)).ne_zero (hq.map _).ne_zero)]
  simp
  intro a _ h
  rw [eq_neg_of_add_eq_zero_left h]; norm_num

end
end MF31.Deletion
