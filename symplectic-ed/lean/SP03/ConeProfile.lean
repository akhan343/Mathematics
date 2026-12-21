module
public import SP03.ConeCutoff

/-! The second finite difference of the cutoff sum at a negative rational
order recovers its multiplicity. This compares whole multisets of pole
orders even when several branches have the same order. -/
@[expose] public section
noncomputable section
namespace SP03.Series.PoleVariation
open DiagPhase DiagonalLoss Gauge.Plane.Pole HahnSeries
set_option maxHeartbeats 900000

/-- Matrix order with zero used as a sentinel for the zero matrix.
Only negative values will be retained. -/
def firstOrder (W : HF) : ℚ := by
  classical
  exact if h : W ≠ 0 then (leading h).choose else 0

theorem firstOrder_eq {q : ℚ} {W : HF} (v : low q W) (n : part q W ≠ 0) :
    firstOrder W = q := by
  have h : W ≠ 0 := fun e => n (by rw [e,part_zero])
  obtain ⟨l,m⟩ := (leading h).choose_spec
  rw [firstOrder,dite_eq_left h]
  exact le_antisymm (le_of_not_gt fun a => n (low_iff.mp l _ a))
    (le_of_not_gt fun a => m (low_iff.mp v _ a))

theorem cost_min (W : HF) {t : ℚ} (ht : t < 0) :
    cost t W = min t (firstOrder W) := by
  unfold firstOrder cost
  split
  · rfl
  exact (min_eq_left ht.le).symm

def negativeProfile {ι : Type} [Fintype ι] (X : ι → HF) : Multiset ℚ :=
  (Finset.univ.val.map fun i => firstOrder (X i)).filter (· < 0)

theorem negativeProfile_count {ι : Type} [Fintype ι] (X : ι → HF)
    {t : ℚ} (ht : t < 0) :
    (negativeProfile X).count t = (Finset.univ.filter (fun i => t = firstOrder (X i))).card := by
  rw [negativeProfile,Multiset.count_filter,ite_eq_left ht,Multiset.count_map]
  rfl

private theorem radius {ι : Type} (X : ι → HF) (s : Finset ι) (t : ℚ) :
    ∃ e : ℚ, 0 < e ∧ ∀ i ∈ s, t ≠ firstOrder (X i) → e ≤ |t-firstOrder (X i)| := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1,one_pos,by simp⟩
  | @insert i s _ ih =>
    obtain ⟨e,a,b⟩ := ih
    by_cases k : t = firstOrder (X i)
    · refine ⟨e,a,?_⟩
      intro j h z
      rcases Finset.mem_insert.mp h with rfl|h
      · exact (z k).elim
      exact b _ h z
    refine ⟨min e |t-firstOrder (X i)|, lt_min a (abs_pos.mpr (sub_ne_zero.mpr k)),?_⟩
    intro j h z
    rcases Finset.mem_insert.mp h with rfl|h
    · exact min_le_right _ _
    exact (min_le_left _ _).trans (b _ h z)

private theorem kink (W : HF) {t e : ℚ} (ht : t < 0) (he : 0 < e) (h : t + e < 0)
    (k : t ≠ firstOrder W → e ≤ |t-firstOrder W|) :
    2 * cost t W - cost (t-e) W - cost (t+e) W =
      if t = firstOrder W then e else 0 := by
  rw [cost_min W ht,cost_min W (show t-e<0 by linarith),cost_min W h]
  split
  next z =>
    rw [← z,min_self,min_eq_left (show t-e ≤ t by linarith),
      min_eq_right (show t ≤ t+e by linarith)]
    ring
  next z =>
    have b := k z
    rcases lt_or_gt_of_ne z with l|r
    · rw [abs_of_neg (sub_neg.mpr l)] at b
      rw [min_eq_left l.le,min_eq_left (show t-e ≤ firstOrder W by linarith),
        min_eq_left (show t+e ≤ firstOrder W by linarith)]
      ring
    rw [abs_of_pos (sub_pos.mpr r)] at b
    rw [min_eq_right r.le,min_eq_right (show firstOrder W ≤ t-e by linarith),
      min_eq_right (show firstOrder W ≤ t+e by linarith)]
    ring

theorem multiplicity_difference {ι : Type} [Fintype ι] (X : ι → HF)
    {t : ℚ} (ht : t < 0) :
    ∃ a : ℚ, 0 < a ∧ t+a < 0 ∧ ∀ e : ℚ, 0 < e → e ≤ a →
      2 * (∑ i, cost t (X i)) - (∑ i, cost (t-e) (X i)) -
        (∑ i, cost (t+e) (X i)) = ((negativeProfile X).count t : ℚ) * e := by
  obtain ⟨r,b,h⟩ := radius X Finset.univ t
  let a := min r (-t/2)
  have u : t+a < 0 := by linarith [show a ≤ -t/2 from min_le_right _ _]
  refine ⟨a,lt_min b (by linarith),u,?_⟩
  intro e he ha
  have hr := ha.trans (show a ≤ r from min_le_left _ _)
  have hm := show t+e < 0 by linarith
  have s (i : ι) := kink (X i) ht he hm
    (fun z => hr.trans (h i (Finset.mem_univ _) z))
  rw [Finset.mul_sum,← Finset.sum_sub_distrib,← Finset.sum_sub_distrib]
  simp only [s,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,negativeProfile_count X ht]

theorem compare_profiles {ι κ : Type} [Fintype ι] [Fintype κ]
    {X : ι → HF} {Y : κ → HF}
    (w : ∀ t : ℚ, t < 0 → (∑ i, cost t (X i)) = ∑ i, cost t (Y i)) :
    negativeProfile X = negativeProfile Y := by
  apply Multiset.ext.mpr
  intro t
  by_cases ht : t < 0
  · obtain ⟨a,b,c,d⟩ := multiplicity_difference X ht
    obtain ⟨u,v,_,g⟩ := multiplicity_difference Y ht
    let e := min a u
    have p : 0 < e := lt_min b v
    have f : e ≤ a := min_le_left _ _
    have j : e ≤ u := min_le_right _ _
    have eq := d e p f
    rw [w t ht,w (t-e) (by linarith),w (t+e) (by linarith),g e p j] at eq
    exact_mod_cast (mul_right_cancel₀ p.ne' eq).symm
  rw [negativeProfile,negativeProfile,Multiset.count_filter,Multiset.count_filter,
    ite_eq_right ht,ite_eq_right ht]

#print axioms firstOrder_eq
#print axioms multiplicity_difference
#print axioms compare_profiles
end SP03.Series.PoleVariation
end

