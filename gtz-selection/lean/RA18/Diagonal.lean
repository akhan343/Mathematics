module
public import RA18.Asymptotic
@[expose] public section
/-! The full constant is visible on a single sequence of dimensions. -/
open Matrix Finset Filter Topology
noncomputable section
namespace RA18
variable {r n m k N : ℕ}

lemma t_mono_step (hr : 0 < r) (hn : r < n) :
    (t r n)^2 ≤ (t r (n+1))^2 := by
  apply (t_sq_le_iff hr hn _).mpr
  intro U ho
  let V : Frame (Fin (n+1)) r := Matrix.of fun i j => Fin.cons (α := fun _ => ℝ) 0 (fun l => U l j) i
  have hv : ortho V := by
    unfold ortho
    rw [← (show Uᵀ * U = 1 from ho)]
    ext j k
    simp [V,Function.swap,Matrix.mul_apply,Fin.sum_univ_succ]
  obtain ⟨e,he,hi⟩ := (t_sq_le_iff hr (show r < n+1 by omega) _).mp le_rfl V hv
  have hne (i) : e i ≠ 0 := by
    intro hz
    exact he (det_eq_zero_of_row_eq_zero i (fun j => by simp [rows,V,hz]))
  let f : Fin r → Fin n := fun i => (e i).pred (hne i)
  have hf (i) : (f i).succ = e i := Fin.succ_pred _ _
  let g : Fin r ↪ Fin n := ⟨f,fun i j h => e.injective (by rw [← hf i,← hf j,h])⟩
  have h : rows V e = rows U g := by
    ext i j
    change V (e i) j = U (f i) j
    rw [← hf i]
    simp [V]
  rw [h] at he hi
  exact ⟨g,he,hi⟩

theorem t_mono (hr : 0 < r) (hn : r < n) (hm : n ≤ m) :
    (t r n)^2 ≤ (t r m)^2 := by
  induction m,hm using Nat.le_induction with
  | base => exact le_rfl
  | succ m hm ih => exact ih.trans (t_mono_step hr (by omega))

theorem t_pad (hr : 0 < r) (hn : r < n) (hk : r ≤ k) :
    (t r n)^2 ≤ (t k (n-r+k))^2 := by
  rw [t_complement hr hn, t_complement (show 0 < k by omega) (show k < n-r+k by omega),
      show n-r+k-k = n-r by omega]
  exact t_mono (by omega) (by omega) (by omega)

theorem ceiling_embed (hr : 0 < r) (hk : r ≤ k) (hN : k < N) :
    ceilingSq r * ((N:ℝ) - k + r + 1 - Higher.count r) ≤ (t k N)^2 := by
  have h := (finite_error hr (show r < N-k+r by omega)).2
  have he := t_pad hr (show r < N-k+r by omega) hk
  rw [show N-k+r-r+k = N by omega] at he
  rw [Nat.cast_add,Nat.cast_sub hN.le] at h
  linarith


theorem ceiling_mono (hr : 0 < r) (hk : r ≤ k) :
    ceilingSq r ≤ ceilingSq k := by
  have hk' : 0 < k := by omega
  let C := ceilingSq r * ((k:ℝ)-r-1+Higher.count r)
  have ht : Tendsto (fun n : ℕ => ceilingSq r - C / n) atTop (𝓝 (ceilingSq r)) := by
    simpa using tendsto_const_nhds (x := ceilingSq r) |>.sub
      (tendsto_const_nhds (x := C) |>.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ)))
  apply le_of_tendsto_of_tendsto ht (normalized_limit hk')
  filter_upwards [eventually_gt_atTop k] with n hn
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
  change ceilingSq r - C / n ≤ (t k n)^2 / n
  rw [le_div_iff₀ hn',sub_mul,div_mul_cancel₀ _ hn'.ne']
  unfold C
  linarith [ceiling_embed hr hk hn]

theorem eventual_lower (hr : 0 < r) {c : ℝ} (hc : c < ceilingSq r)
    {d N : ℕ → ℕ} (hd : Tendsto d atTop atTop) (hN : ∀ᶠ j in atTop, d j < N j)
    (hs : Tendsto (fun j => (d j:ℝ) / N j) atTop (𝓝 0)) :
    ∀ᶠ j in atTop, c < normalizedSq (d j) (N j) := by
  have ht : Tendsto N atTop atTop := tendsto_atTop_mono' atTop
    (hN.mono fun _ h => h.le) hd
  have h0 : Tendsto (fun j => ((r:ℝ)+1-Higher.count r) / N j) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp ht)
  have hl : Tendsto (fun j => ceilingSq r * (1 - (d j:ℝ)/N j +
      ((r:ℝ)+1-Higher.count r) / N j)) atTop (𝓝 (ceilingSq r)) := by
    simpa using (((tendsto_const_nhds (x := (1:ℝ))).sub hs).add h0).const_mul (ceilingSq r)
  filter_upwards [hd.eventually_ge_atTop r,hN,hl.eventually (eventually_gt_nhds hc)] with j hj hn h
  have hn' : 0 < (N j:ℝ) := by exact_mod_cast (by omega : 0 < N j)
  refine lt_of_lt_of_le h ?_
  unfold normalizedSq
  rw [le_div_iff₀ hn']
  change ceilingSq r * (1 - (d j:ℝ)/N j + ((r:ℝ)+1-Higher.count r) / N j) * N j ≤ _
  rw [mul_assoc,add_mul,sub_mul,one_mul,div_mul_cancel₀ _ hn'.ne',div_mul_cancel₀ _ hn'.ne']
  convert ceiling_embed hr hj hn using 1
  ring


/-- Any tested constant, including the target 1, can be recovered from a
single increasingly tall sequence, with arbitrarily small slack. -/
theorem tall_iff {d N : ℕ → ℕ} (hd : Tendsto d atTop atTop)
    (hN : ∀ᶠ j in atTop, d j < N j)
    (hs : Tendsto (fun j => (d j:ℝ) / N j) atTop (𝓝 0)) (C : ℝ) :
    (∀ n r : ℕ, 0 < r → r < n → normalizedSq r n ≤ C) ↔
      ∀ ε : ℝ, 0 < ε → ∃ᶠ j in atTop, normalizedSq (d j) (N j) ≤ C + ε := by
  constructor
  · intro h ε hε
    apply Eventually.frequently
    filter_upwards [hd.eventually_gt_atTop 0,hN] with j hj hn
    exact (h _ _ hj hn).trans (le_add_of_nonneg_right hε.le)
  intro h n r hr hn
  by_contra! hh
  obtain ⟨c,hc,hc'⟩ := exists_between (hh.trans_le (normalized_le hr hn))
  apply h (c-C) (sub_pos.mpr hc)
  filter_upwards [eventual_lower hr hc' hd hN hs] with j hj
  exact not_le.mpr (by linarith)

lemma quadratic_sizes : ∀ᶠ j : ℕ in atTop, j < j^2 := by
  filter_upwards [eventually_gt_atTop 1] with j hj
  nlinarith

lemma quadratic_ratio : Tendsto (fun j : ℕ => (j:ℝ) / (↑(j^2:ℕ):ℝ)) atTop (𝓝 0) := by
  have h := tendsto_const_nhds (x := (1:ℝ)) |>.div_atTop
    (tendsto_natCast_atTop_atTop (R := ℝ))
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with j hj
  have hp : 0 < (j:ℝ) := by exact_mod_cast hj
  push_cast
  field_simp


theorem diagonal_bound_iff (C : ℝ) :
    (∀ n r : ℕ, 0 < r → r < n → (t r n)^2 ≤ C * n) ↔
      ∀ ε : ℝ, 0 < ε → ∃ᶠ j : ℕ in atTop, normalizedSq j (j^2) ≤ C + ε := by
  refine Iff.trans ?_ (tall_iff (d := fun j => j) (N := fun j => j^2)
    tendsto_id quadratic_sizes quadratic_ratio C)
  apply forall_congr'
  intro n
  apply forall_congr'
  intro r
  apply forall_congr'
  intro hr
  apply forall_congr'
  intro hn
  exact (div_le_iff₀ (show 0 < (n:ℝ) by exact_mod_cast (by omega : 0 < n))).symm

theorem diagonal_iff : Conjecture ↔
    ∀ ε : ℝ, 0 < ε → ∃ᶠ j : ℕ in atTop, normalizedSq j (j^2) ≤ 1 + ε := by
  rw [← diagonal_bound_iff]
  simp only [one_mul]
  exact ⟨fun h n r hr hn => (t_sq_le_n_iff hr hn).mpr (h n r hr hn),
    fun h n r hr hn => (t_sq_le_n_iff hr hn).mp (h n r hr hn)⟩

theorem diagonal_gap (h : ¬ Conjecture) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ j : ℕ in atTop, 1 + ε < normalizedSq j (j^2) := by
  rw [diagonal_iff] at h
  push Not at h
  exact h

#print axioms t_pad
#print axioms ceiling_mono
#print axioms tall_iff
#print axioms diagonal_bound_iff
#print axioms diagonal_iff
#print axioms diagonal_gap
end RA18

