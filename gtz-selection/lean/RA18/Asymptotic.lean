module
public import RA18.Simplex
public import RA18.Higher
@[expose] public section

/-! Fixed-rank convergence with a uniform finite-size relative error.
A strict failure at one size propagates to every sufficiently large size. -/
open Matrix Finset Filter Topology
noncomputable section
namespace RA18
variable {n m r : ℕ}

theorem rounded_rows (hm : 0 < m) (U : Frame (Fin m) r) (ho : ortho U)
    (hn : Higher.count r ≤ n) :
    ∃ f : Fin n → Fin m, ∀ x : Fin r → ℝ,
      (((n:ℝ)+1-Higher.count r)/m) * (x ⬝ᵥ x) ≤ ∑ i, ((U *ᵥ x) (f i))^2 := by
  classical
  let c : ℝ := ((n:ℝ)+1-Higher.count r)/m
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
  have hc : 0 < c := div_pos (by linarith [show (Higher.count r:ℝ) ≤ n by exact_mod_cast hn]) hm'
  obtain ⟨s,u,hsc,hpu,hmass,he⟩ := Higher.moments U (fun _ => c) (fun _ => hc.le)
  let p : s → ℕ := fun i => ⌈u i⌉₊
  have hc' : (m:ℝ)*c = (n:ℝ)+1-Higher.count r := mul_div_cancel₀ _ hm'.ne'
  have hcard : ∑ i : s, p i ≤ n := by
    by_cases hs : Nonempty s
    · have hsum : ∑ i : s, (p i:ℝ) < ∑ i : s, (u i + 1) := by
        exact sum_lt_sum_of_nonempty univ_nonempty (fun i _ =>
          Nat.ceil_lt_add_one (hpu i i.property).le)
      rw [sum_add_distrib,sum_coe_sort,sum_const,card_univ,Fintype.card_coe,
        nsmul_eq_mul,mul_one] at hsum
      rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,hc'] at hmass
      have hlt : (∑ i : s, (p i:ℝ)) < (n:ℝ)+1 := by
        linarith [show (s.card:ℝ) ≤ Higher.count r by exact_mod_cast hsc]
      have ht : ∑ i : s, p i < n+1 := by exact_mod_cast hlt
      omega
    have : IsEmpty s := not_nonempty_iff.mp hs
    simp
  let T := (i : s) × Fin (p i)
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := T) (β := Fin n)
    (by simpa [T,Fintype.card_sigma] using hcard)
  let f := Function.extend e (fun j : T => (j.1.val : Fin m)) (fun _ => ⟨0,hm⟩)
  have hf (j : T) : f (e j) = j.1.val := e.injective.extend_apply _ _ j
  refine ⟨f,fun x => ?_⟩
  calc
    _ = ∑ i ∈ s, u i * ((U *ᵥ x) i)^2 := by
      rw [he,← mul_sum,← norm_eq ho x]
      simp only [dotProduct,sq,c]
    _ ≤ ∑ i : s, (p i:ℝ) * ((U *ᵥ x) i)^2 := by
      rw [← sum_coe_sort]
      exact sum_le_sum (fun i _ => mul_le_mul_of_nonneg_right (Nat.le_ceil _) (sq_nonneg _))
    _ = ∑ i ∈ univ.map e, ((U *ᵥ x) (f i))^2 := by
      rw [sum_map]
      simp [T,hf,Fintype.sum_sigma,nsmul_eq_mul]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)

theorem t_compare (hr : 0 < r) (hm : r < m) (hn : r < n)
    (hd : Higher.count r ≤ n) :
    (t r m)^2 / m ≤ (t r n)^2 / ((n:ℝ)+1-Higher.count r) := by
  have hm' : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hd' : 0 < (n:ℝ)+1-Higher.count r := by
    linarith [show (Higher.count r:ℝ) ≤ n by exact_mod_cast hd]
  let c := ((n:ℝ)+1-Higher.count r)/m
  have hc : 0 < c := div_pos hd' hm'
  rw [div_le_iff₀ hm',show (t r n)^2 / ((n:ℝ)+1-Higher.count r) * m = (t r n)^2 / c by
    unfold c; rw [div_div_eq_mul_div,div_mul_eq_mul_div]]
  apply (t_sq_le_iff hr hm _).mpr
  intro U ho
  obtain ⟨f,hf⟩ := rounded_rows (by omega) U ho hd
  let B := U.submatrix f id
  have hb : full B := by
    intro x y he
    apply sub_eq_zero.mp
    by_contra hn'
    have hz : B *ᵥ (x-y) = 0 := by rw [mulVec_sub,he,sub_self]
    have h := (mul_pos hc (self_pos hn')).trans_le (hf _)
    have h' (i : Fin n) : (U *ᵥ (x-y)) (f i) = 0 := congrFun hz i
    simp [h'] at h
  obtain ⟨e,he⟩ := pull_energy ((t_sq_le_iff hr hn _).mp le_rfl) B hb
  have hfloor (x) : x ⬝ᵥ x ≤ ((t r n)^2/c) * ((rows B e *ᵥ x) ⬝ᵥ (rows B e *ᵥ x)) := by
    rw [div_mul_eq_mul_div,le_div_iff₀ hc,mul_comm _ c]
    refine le_trans (hf x) (le_trans ?_ (he x))
    simp only [dotProduct,sq]
    exact le_rfl
  have hdet : (rows B e).det ≠ 0 := by
    intro hz
    obtain ⟨x,hx,hz⟩ := exists_mulVec_eq_zero_iff.mpr hz
    specialize hfloor x
    rw [hz,zero_dotProduct,mul_zero] at hfloor
    exact (self_pos hx).not_ge hfloor
  have hi : Function.Injective (f ∘ e) := by
    intro i j hij
    by_contra hne
    exact hdet (det_zero_of_row_eq hne (show rows B e i = rows B e j from congrArg U hij))
  let g : Fin r ↪ Fin m := ⟨f ∘ e,hi⟩
  refine ⟨g,hdet,fun y => ?_⟩
  change ((rows B e)⁻¹ *ᵥ y) ⬝ᵥ ((rows B e)⁻¹ *ᵥ y) ≤ _ * _
  simpa only [mulVec_mulVec,mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet),one_mulVec]
    using hfloor ((rows B e)⁻¹ *ᵥ y)


def normalizedSq (r n : ℕ) : ℝ := (t r n)^2/n
def ratios (r : ℕ) := normalizedSq r '' Set.Ioi r
def ceilingSq (r : ℕ) := sSup (ratios r)

lemma ratios_nonempty (r : ℕ) : (ratios r).Nonempty :=
  ⟨_,r+1,Nat.lt_succ_self r,rfl⟩

lemma ratios_upper (hr : 0 < r) (hn : r < n) (hd : Higher.count r ≤ n) :
    (t r n)^2 / ((n:ℝ)+1-Higher.count r) ∈ upperBounds (ratios r) := by
  rintro _ ⟨m,hm,rfl⟩
  exact t_compare hr hm hn hd

theorem normalized_le (hr : 0 < r) (hn : r < n) : normalizedSq r n ≤ ceilingSq r := by
  have hb : BddAbove (ratios r) :=
    ⟨_,ratios_upper hr (show r < r+1+Higher.count r by omega) (by omega)⟩
  exact le_csSup hb ⟨n,hn,rfl⟩

theorem ceiling_ge_one (hr : 0 < r) : 1 ≤ ceilingSq r := by
  apply le_trans _ (normalized_le hr (Nat.lt_succ_self r))
  unfold normalizedSq
  rw [le_div_iff₀ (by positivity),one_mul]
  exact lower_sq hr (Nat.lt_succ_self r)

theorem finite_error (hr : 0 < r) (hn : r < n) :
    0 ≤ ceilingSq r * n - (t r n)^2 ∧
    ceilingSq r * n - (t r n)^2 ≤ ceilingSq r * ((Higher.count r:ℝ)-1) := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
  refine ⟨sub_nonneg.mpr ((div_le_iff₀ hn').mp (normalized_le hr hn)),?_⟩
  by_cases hd : Higher.count r ≤ n
  · have he : ceilingSq r ≤ (t r n)^2 / ((n:ℝ)+1-Higher.count r) :=
      csSup_le (ratios_nonempty r) (ratios_upper hr hn hd)
    have hp : 0 < (n:ℝ)+1-Higher.count r := by
      linarith [show (Higher.count r:ℝ) ≤ n by exact_mod_cast hd]
    linarith [(le_div_iff₀ hp).mp he]
  have hl : (n:ℝ)+1 ≤ Higher.count r := by exact_mod_cast (show n+1 ≤ Higher.count r by omega)
  exact (sub_le_self _ (sq_nonneg _)).trans
    (mul_le_mul_of_nonneg_left (by linarith) (zero_le_one.trans (ceiling_ge_one hr)))

theorem normalized_limit (hr : 0 < r) :
    Tendsto (normalizedSq r) atTop (𝓝 (ceilingSq r)) := by
  let K := ceilingSq r * ((Higher.count r:ℝ)-1)
  have ht : Tendsto (fun n : ℕ => ceilingSq r - K / n) atTop (𝓝 (ceilingSq r)) := by
    simpa using tendsto_const_nhds (x := ceilingSq r) |>.sub
      (tendsto_const_nhds (x := K) |>.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ)))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' ht tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop r] with n hn
    have hn' : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
    unfold normalizedSq K
    rw [le_div_iff₀ hn',sub_mul,div_mul_cancel₀ _ hn'.ne']
    linarith [(finite_error hr hn).2]
  filter_upwards [eventually_gt_atTop r] with n hn using normalized_le hr hn

theorem eventually_failure (hr : 0 < r) (hm : r < m) (h : ¬ statement m r) :
    ∀ᶠ n in atTop, ¬ statement n r := by
  have hm' : 0 < (m:ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hlt : 1 < normalizedSq r m := by
    rw [normalizedSq,lt_div_iff₀ hm',one_mul]
    exact lt_of_not_ge ((t_sq_le_n_iff hr hm).not.mpr h)
  have hh := (normalized_limit hr).eventually (eventually_gt_nhds (hlt.trans_le (normalized_le hr hm)))
  filter_upwards [eventually_gt_atTop r,hh] with n hn h1 hgood
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
  exact h1.not_ge ((div_le_iff₀ hn').mpr (by rw [one_mul]; exact (t_sq_le_n_iff hr hn).mpr hgood))

theorem cofinal_iff (hr : 0 < r) :
    (∀ n, r < n → statement n r) ↔ ∃ᶠ n in atTop, statement n r := by
  constructor
  · intro h
    exact (show ∀ᶠ n in atTop, statement n r from
      (eventually_gt_atTop r).mono fun n hn => h n hn).frequently
  intro h m hm
  exact by_contra fun hn => h (eventually_failure hr hm hn)

theorem ceiling_iff (hr : 0 < r) :
    ceilingSq r = 1 ↔ ∀ n, r < n → statement n r := by
  constructor
  · intro h n hn
    have hn' : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
    apply (t_sq_le_n_iff hr hn).mp
    simpa [h] using (div_le_iff₀ hn').mp (normalized_le hr hn)
  intro h
  refine le_antisymm (csSup_le (ratios_nonempty r) ?_) (ceiling_ge_one hr)
  rintro _ ⟨n,hn,rfl⟩
  change r < n at hn
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
  exact (div_le_iff₀ hn').mpr (by rw [one_mul]; exact (t_sq_le_n_iff hr hn).mpr (h n hn))

theorem conjecture_cofinal_iff :
    Conjecture ↔ ∀ r : ℕ, 0 < r → ∃ᶠ n in atTop, statement n r :=
  ⟨fun h r hr => (cofinal_iff hr).mp (fun n hn => h n r hr hn),
   fun h n r hr hn => (cofinal_iff hr).mpr (h r hr) n hn⟩

#print axioms t_compare
#print axioms finite_error
#print axioms normalized_limit
#print axioms eventually_failure
#print axioms conjecture_cofinal_iff
end RA18

