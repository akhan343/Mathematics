module
public import Mathlib
@[expose] public section

/-! A common parameter for the upper envelopes of the six diagonal excesses. -/

open Matrix Finset
noncomputable section
namespace RA18.Adapt

def env (z w : ℝ) := 2*w*(1-w)/(z+3*w)

def slope (z y : ℝ) := (2*z - 4*z*y - 6*y^2)/(z + 3*y)^2

theorem tangent {z x y : ℝ} (hz : 0 < z) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    env z x ≤ env z y + slope z y * (x-y) := by
  have hd : 0 < z + 3*y := by positivity
  have hd' : 0 < z + 3*x := by positivity
  have h : env z y + slope z y * (x-y) - env z x =
      2*z*(z+3)*(x-y)^2 / ((z+3*y)^2 * (z+3*x)) := by
    unfold env slope
    field_simp
    ring
  exact sub_nonneg.mp (h.symm ▸ (by positivity :
    0 ≤ 2*z*(z+3)*(x-y)^2 / ((z+3*y)^2 * (z+3*x))))

theorem average {ι : Type} {s : Finset ι} {w : ι → ℝ} {z y : ℝ} (hz : 0 < z)
    (hy : 0 ≤ y) (hw : ∀ i ∈ s, 0 ≤ w i) (hs : ∑ i ∈ s, w i = s.card * y) :
    (∑ i ∈ s, env z (w i)) ≤ s.card * env z y := by
  have h := sum_le_sum (s := s) fun i hi => tangent hz (hw i hi) hy
  simpa only [sum_add_distrib,sum_const,nsmul_eq_mul,←mul_sum,sum_sub_distrib,
    hs,sub_self,mul_zero,add_zero] using h

theorem touch (P : Matrix (Fin 6) (Fin 6) ℝ) (w : Fin 6 → ℝ)
    (htr : P.trace = 3) (hw : ∀ i, 0 < w i) (hs : ∑ i, w i = 0.8)
    (hp : ∀ i, P i i < w i + env 0.2 (w i)) :
    ∃ z : ℝ, 0.2 < z ∧ z ≤ 0.231 ∧ ∃ i, P i i = w i + env z (w i) ∧
      (∀ j, P j j ≤ w j + env z (w j)) ∧
      (∀ j, 2.2 ≤ env z (w j) + 5 * env z ((0.8 - w j) / 5)) ∧ ∀ j, w j ≤ 0.8 := by
  let x := fun i => P i i - w i
  have hsum : ∑ i, x i = 2.2 := by
    unfold x
    rw [sum_sub_distrib,hs]
    change P.trace - 0.8 = 2.2
    linarith
  have hw' j : w j ≤ 0.8 := (single_le_sum (fun i _ => (hw i).le)
    (mem_univ j)).trans_eq hs
  have hex : (univ.filter fun i => 0 < x i).Nonempty := by
    by_contra hn
    have hle (i) : x i ≤ 0 := not_lt.mp (fun hi => hn ⟨i,mem_filter.mpr ⟨mem_univ i,hi⟩⟩)
    linarith [sum_nonpos (s := univ) (fun i _ => hle i)]
  let r := fun i => 2*w i*(1-w i)/x i - 3*w i
  obtain ⟨i,hi,hmin⟩ := exists_min_image _ r hex
  have hxi := (mem_filter.mp hi).2
  let z := r i
  have hz : 0.2 < z := by
    have hle : x i < env 0.2 (w i) := by unfold x; linarith [hp i]
    have h := (lt_div_iff₀ (show 0 < 0.2 + 3*w i by linarith [hw i])).mp hle
    exact lt_sub_iff_add_lt.mpr ((lt_div_iff₀ hxi).mpr (by linarith))
  have hz' : 0 < z := by linarith
  have den (j) : 0 < z + 3*w j := by linarith [hw j]
  have hi' : x i = env z (w i) := by
    apply (eq_div_iff (den i).ne').mpr
    unfold z r
    field_simp
    ring
  have hj (j) : x j ≤ env z (w j) := by
    apply (le_div_iff₀ (den j)).mpr
    by_cases hxj : 0 < x j
    · have h : z ≤ r j := hmin j (mem_filter.mpr ⟨mem_univ j,hxj⟩)
      exact le_trans (le_of_eq (mul_comm _ _)) ((le_div_iff₀ hxj).mp (le_sub_iff_add_le.mp h))
    have ht : 0 ≤ 2*w j*(1-w j) := by
      have h0 := hw j
      have h1 : 0 ≤ 1-w j := by linarith [hw' j]
      positivity
    exact (mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hxj) (den _).le).trans ht
  have hlo : 2.2 ≤ ∑ j, env z (w j) :=
    hsum.symm.le.trans (sum_le_sum (fun j _ => hj j))
  have hhi : z ≤ 0.231 := by
    have h := hlo.trans (average (s := univ) hz' (show (0:ℝ) ≤ 2/15 by norm_num)
      (fun j _ => (hw j).le) (by rw [hs]; norm_num))
    norm_num [env] at h
    have hx : 0 < z + 3*(2/15:ℝ) := by linarith
    field_simp at h
    linarith
  refine ⟨z,hz,hhi,i,?_,?_,?_,hw'⟩
  · unfold x at hi'
    linarith
  · intro j
    have h := hj j
    unfold x at h
    linarith
  intro j
  have hcard : (univ.erase j).card = 5 := by
    rw [card_erase_of_mem (mem_univ j)]
    norm_num
  have hsum' : ∑ i ∈ univ.erase j, w i = (univ.erase j).card * ((0.8 - w j)/5) := by
    rw [sum_erase_eq_sub (mem_univ j),hs,hcard]
    norm_num
    ring
  have h := average hz' (by linarith [hw' j] : 0 ≤ (0.8 - w j)/5)
    (fun i _ => (hw i).le) hsum'
  rw [hcard] at h
  rw [←sum_erase_add _ _ (mem_univ j)] at hlo
  norm_num only [Nat.cast_ofNat] at h
  linarith

#print axioms touch

theorem two (P : Matrix (Fin 6) (Fin 6) ℝ) (w : Fin 6 → ℝ) (z : ℝ)
    (htr : P.trace = 3) (hw : ∀ i, 0 < w i) (hs : ∑ i, w i = 0.8)
    (hz : 0 < z) (hp : ∀ i, P i i ≤ w i + env z (w i))
    (j k : Fin 6) (hjk : j ≠ k) :
    2.2 ≤ env z (w j) + env z (w k) + 4 * env z ((0.8 - w j - w k) / 4) := by
  have hle := sum_le_sum (s := univ) (fun i _ => hp i)
  rw [sum_add_distrib,hs] at hle
  change P.trace ≤ _ at hle
  have hj := mem_univ j
  have hk := mem_erase.mpr ⟨hjk.symm,mem_univ k⟩
  let s := (univ.erase j).erase k
  have hcard : s.card = 4 := by
    unfold s
    rw [card_erase_of_mem hk,card_erase_of_mem hj]
    norm_num
  have hsum' : ∑ i ∈ s, w i = 0.8 - w j - w k := by
    unfold s
    rw [sum_erase_eq_sub hk,sum_erase_eq_sub hj,hs]
  have hpos : 0 ≤ (0.8 - w j - w k)/4 := by
    rw [←hsum']
    exact div_nonneg (sum_nonneg (fun i _ => (hw i).le)) (by norm_num)
  have he : ∑ i ∈ s, w i = s.card * ((0.8 - w j - w k)/4) := by
    rw [hsum',hcard]
    norm_num
    ring
  have h := average hz hpos (fun i _ => (hw i).le) he
  rw [hcard] at h
  norm_num only [Nat.cast_ofNat] at h
  unfold s at h
  rw [sum_erase_eq_sub hk,sum_erase_eq_sub hj] at h
  linarith

theorem env_anti {z u t : ℝ} (hz : 0 < z) (hu : z ≤ u) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    env u t ≤ env z t :=
  div_le_div_of_nonneg_left (mul_nonneg (by positivity) (sub_nonneg.mpr ht'))
    (by positivity) (by linarith)

theorem weight_range_sharp (z t : ℝ) (hz : 0.2 ≤ z) (ht : 0 < t) (hv : t ≤ 0.8)
    (h : 2.2 ≤ env z t + 5 * env z ((0.8-t)/5)) : 0.038 ≤ t ∧ t ≤ 0.287 := by
  have h1 := env_anti (by norm_num : (0:ℝ) < 0.2) hz ht.le (by linarith)
  have h2 := env_anti (by norm_num : (0:ℝ) < 0.2) hz
    (by linarith : 0 ≤ (0.8-t)/5) (by linarith)
  have he : 2.2 ≤ env 0.2 t + 5 * env 0.2 ((0.8-t)/5) := by linarith
  have ha : 0 < 0.2 + 3*t := by linarith
  have hb : 0 < 0.2 + 3*((0.8-t)/5) := by linarith
  have hq : 0 ≤ -0.0304 + 0.896*t - 2.76*t^2 := by
    unfold env at he
    rw [←mul_div_assoc,div_add_div _ _ ha.ne' hb.ne'] at he
    have hi := (le_div_iff₀ (mul_pos ha hb)).mp he
    linarith only [hi]
  exact ⟨by nlinarith only [hq,sq_nonneg (t-0.038)],
    by nlinarith only [hq,sq_nonneg (t-0.287)]⟩

theorem weight_range (z t : ℝ) (hz : 0.2 ≤ z) (_hu : z ≤ 0.231) (ht : 0 < t)
    (hv : t ≤ 0.8) (h : 2.2 ≤ env z t + 5 * env z ((0.8-t)/5)) :
    0.03 ≤ t ∧ t ≤ 0.3 := by
  obtain ⟨hl,hr⟩ := weight_range_sharp z t hz ht hv h
  exact ⟨by linarith,by linarith⟩

#print axioms two
#print axioms weight_range

end RA18.Adapt
