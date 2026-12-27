module
public import RA18.Poly
public import RA18.Adaptive
@[expose] public section

/-! The trace comparison at mass four fifths. -/
open Finset
noncomputable section
namespace RA18.Adapt

def major (z t : ℝ) :=
  t + env z t * (2*z+3*(0.03+t)) / (0.2+2*(0.03+t))

def loss (z l : ℝ) :=
  (z-0.2)*(major z l/l) / (1 + (z-0.2)*(major z l/l - 1)/2)

variable {z t l w : ℝ}

lemma major_mono (hz : 0.2 ≤ z) (ht : 0.03 ≤ t) (hv : t ≤ 0.3) (hw : 0.03 ≤ w) :
    t + env z t*(2*z+3*(w+t))/(0.2+2*(w+t)) ≤ major z t := by
  have ht' : 0 < t := by linarith
  have hw' : 0 < w := by linarith
  have hz' : 0 < z := by linarith
  have h1 : 0 ≤ env z t := by
    have : 0 < 1-t := by linarith
    unfold env; positivity
  unfold major
  apply add_le_add le_rfl
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  apply le_of_sub_nonneg
  have h2 : 0 ≤ 4*z-0.6 := by linarith
  linarith only [mul_nonneg h1 (mul_nonneg (sub_nonneg.mpr hw) h2)]

lemma major_range (hz : 0.2 ≤ z) (hu : z ≤ 0.231) (hl : 0.03 ≤ l) (hk : l ≤ 0.3) :
    1 ≤ major z l/l ∧ major z l/l ≤ 18 := by
  have hl' : 0 < l := by linarith
  have hz' : 0 < z := by linarith
  have hf : 0 ≤ env z l := by
    have : 0 < 1-l := by linarith
    unfold env; positivity
  have ha : env z l ≤ 7*l := by
    rw [env,div_le_iff₀ (by positivity)]
    nlinarith
  have hb : 2*z+3*(0.03+l) ≤ 2.1*(0.2+2*(0.03+l)) := by linarith
  unfold major
  constructor
  · rw [le_div_iff₀ hl',one_mul]
    exact le_add_of_nonneg_right (by positivity)
  · rw [div_le_iff₀ hl']
    have hh : env z l*(2*z+3*(0.03+l))/(0.2+2*(0.03+l)) ≤ env z l*2.1 := by
      rw [div_le_iff₀ (by positivity),mul_assoc]
      exact mul_le_mul_of_nonneg_left hb hf
    linarith

lemma loss_range (hz : 0.2 ≤ z) (hu : z ≤ 0.231) (hl : 0.03 ≤ l) (hk : l ≤ 0.3) :
    0 ≤ loss z l ∧ loss z l < 1 := by
  obtain ⟨h,h'⟩ := major_range hz hu hl hk
  have hd := sub_nonneg.mpr hz
  have h1 := sub_nonneg.mpr h
  have h2 : 0 < major z l/l := by linarith
  unfold loss
  constructor
  · positivity
  · rw [div_lt_iff₀ (by positivity)]
    nlinarith

lemma correction {q v a e : ℝ} (he : 0 ≤ e) (he' : e ≤ z-0.2)
    (hz : 0.2 ≤ z) (hu : z ≤ 0.231) (hl : 0.03 ≤ l) (hk : l ≤ 0.3)
    (hv : l ≤ v) (ha : a = max (q-v) 0) (hm : q+a ≤ major z l) :
    q+a-loss z l*a ≤ (q+a)/(1+e*a/(q-a)) := by
  have h0 := sub_nonneg.mpr hz
  have hl' : 0 < l := by linarith
  have hn : 0 ≤ a := ha.symm ▸ le_max_right _ _
  rcases hn.eq_or_lt with h|h
  · simp [← h]
  have heq : q-a = v := by
    rw [ha] at h
    have hg := (lt_max_iff.mp h).resolve_right (lt_irrefl 0)
    rw [ha,max_eq_left hg.le]
    ring
  have hv' : 0 < v := by linarith
  have hq : 0 < q+a := by linarith
  have h1 : q+a ≤ (major z l/l)*v := by
    apply hm.trans
    rw [div_mul_eq_mul_div,le_div_iff₀ hl']
    exact mul_le_mul_of_nonneg_left hv (by linarith)
  obtain ⟨h2,_⟩ := major_range hz hu hl hk
  let R := major z l/l
  have h3 : 0 ≤ R-1 := sub_nonneg.mpr h2
  have h4 : 0 ≤ R := by linarith
  have h6 : e*(q+a)*(1+(z-0.2)*(R-1)/2) ≤
      (z-0.2)*R*(v+e*a) := by
    change q+a ≤ R*v at h1
    have hh := mul_nonneg (sub_nonneg.mpr he') (mul_nonneg h4 hv'.le)
    have h8 := mul_nonneg he (mul_nonneg (show 0 ≤ 1-(z-0.2)/2 by linarith)
      (sub_nonneg.mpr h1))
    linarith only [hh,h8,congrArg (fun x => (z-0.2)*R*e*x) heq]
  rw [heq,le_div_iff₀ (by positivity)]
  unfold loss
  change (q+a-((z-0.2)*R/(1+(z-0.2)*(R-1)/2))*a)*(1+e*a/v) ≤ _
  have hd : 0 < 1+(z-0.2)*(R-1)/2 := by positivity
  field_simp
  linarith only [mul_le_mul_of_nonneg_right h6 h.le]

/-- A division-free test. Its numerator is checked on a rectangular box. -/
lemma cleared {d a b A B H I K u v Y : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hh : 0 < H) (hi : 0 < I) (hk : 0 < K)
    (hl : 0 < l) (he : v = 2*l*(1-l)) :
    let R := b*I+B*2*(1-l)
    let m := t+u/H*A/a
    let n := (l+v/I*B/b)/l
    let y := Y*(4-Y)*2/K
    ∀ c₀ : ℝ, ((1-d-t)*a*H-A*u)*(b*I-d*(b*I+R)/2)*K-d*R*(H*t+u)*a*K-
        c₀*a*b*(u*I*K+v*H*K+2*Y*(4-Y)*H*I-2.2*H*I*K) =
        (a*b*H*I*K)*((1-d-m)*(1-d*(1+n)/2)-d*n*(t+u/H)-
          c₀*(u/H+v/I+y-2.2)) := by
  intro R m n y c
  dsimp only [R,m,n,y]
  subst v
  field_simp
  ring



lemma strict_loss (hz : 0.2 ≤ z) (hu : z ≤ 0.231) (ht : 0.03 ≤ t) (hv : t ≤ 0.3)
    (hl : 0.03 ≤ l) (hk : l ≤ 0.3)
    (hj : 2.2 ≤ env z t + env z l + 4 * env z ((0.8 - t - l) / 4))
    (hF : 0 < poly z t l) :
    loss z l * (t+env z t) < (1-loss z l)*(1-(z-0.2)-major z t) := by
  have hz' : 0 < z := by linarith
  have ht' : 0 < t := by linarith
  have hl' : 0 < l := by linarith
  let Y := 0.8-t-l
  have hy : 0 < Y := by unfold Y; linarith
  have hk' : 0 < 4*z+3*Y := by positivity
  have he := cleared (t := t) (d := z-0.2)
    (A := 2*z+3*(0.03+t)) (B := 2*z+3*(0.03+l)) (Y := Y) (u := 2*t*(1-t))
    (by positivity : 0 < 0.2+2*(0.03+t)) (by positivity : 0 < 0.2+2*(0.03+l))
    (by positivity : 0 < z+3*t) (by positivity : 0 < z+3*l) hk' hl' rfl (11*z-0.8)
  have he' := lt_of_lt_of_eq hF he
  have h1 := pos_of_mul_pos_right he' (by positivity)
  have heq : Y*(4-Y)*2/(4*z+3*Y) = 4*env z (Y/4) := by
    unfold env
    field_simp
  rw [heq] at h1
  let d := z-0.2
  let R := major z l/l
  have h2 : d*R*(t+env z t) < (1-d-major z t)*(1-d*(1+R)/2) := by
    change 0 < (1-d-major z t)*(1-d*(1+R)/2)-d*R*(t+env z t)-
      (11*z-0.8)*(env z t+env z l+4*env z (Y/4)-2.2) at h1
    have h3 : 0 ≤ (11*z-0.8)*(env z t+env z l+4*env z (Y/4)-2.2) :=
      mul_nonneg (by linarith) (sub_nonneg.mpr hj)
    linarith only [h1,h3]
  have hd : 0 ≤ d := sub_nonneg.mpr hz
  have hR : 0 ≤ R-1 := sub_nonneg.mpr (major_range hz hu hl hk).1
  have hD : 0 < 1+d*(R-1)/2 := by positivity
  unfold loss
  change (d*R/(1+d*(R-1)/2))*(t+env z t) < (1-d*R/(1+d*(R-1)/2))*(1-d-major z t)
  generalize env z t = a at h2 ⊢
  generalize major z t = b at h2 ⊢
  field_simp
  linarith only [h2]

variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma trace_loss (q v W : ι → ℝ) (hz : 0.2 ≤ z) (hu : z ≤ 0.231)
    (hrange : ∀ i, 0.03 ≤ W i ∧ W i ≤ 0.3)
    (hsq : ∑ i, q i = 2) (hsv : ∑ i, v i = 1+(z-0.2))
    (hb : ∀ i, W i ≤ v i ∧ q i ≤ W i + env z (W i) ∧
      q i + max (q i-v i) 0 ≤ major z (W i))
    (hpair : ∀ j k, j ≠ k → loss z (W k) * (W j+env z (W j)) <
      (1-loss z (W k))*(1-(z-0.2)-major z (W j)))
    (hn : Fintype.card ι = 5)
    (a : ι → ℝ) (ha : ∀ i, a i = max (q i-v i) 0)
    (hs : ∑ i, a i ≤ 1) (j : ι)
    (htr : ∑ i ∈ univ.erase j, (q i+a i)/(1+(1-∑ k,a k)*a i/(q i-a i)) ≤ 2) :
    False := by
  have hex : (univ.erase j).Nonempty := by
    rw [← card_pos,card_erase_of_mem (mem_univ _),card_univ,hn]
    decide
  obtain ⟨k,hk,hmax⟩ := exists_max_image (univ.erase j) (fun i => loss z (W i)) hex
  let C := loss z (W k)
  have hC : 0 ≤ C ∧ C < 1 := loss_range hz hu (hrange k).1 (hrange k).2
  have he : 1-∑ i,a i ≤ z-0.2 := by
    have h := sum_le_sum (s := univ) fun i _ => (le_max_left (q i-v i) 0).trans_eq (ha i).symm
    rw [sum_sub_distrib,hsq,hsv] at h
    linarith
  have h1 : ∑ i ∈ univ.erase j, (q i+a i-C*a i) ≤ 2 := by
    refine le_trans (sum_le_sum fun i hi => ?_) htr
    have h0 : 0 ≤ a i := (le_max_right _ _).trans_eq (ha i).symm
    apply le_trans (sub_le_sub_left (mul_le_mul_of_nonneg_right (hmax i hi) h0) (q i+a i))
    exact correction (sub_nonneg.mpr hs) he hz hu (hrange i).1 (hrange i).2
      (hb i).1 (ha i) (by rw [ha]; exact (hb i).2.2)
  rw [sum_erase_eq_sub (mem_univ _),sum_sub_distrib,sum_add_distrib,← mul_sum,hsq] at h1
  have h2 : (1-C)*(1-(z-0.2)-major z (W j)) ≤ C*(W j+env z (W j)) := by
    have h3 : 1-(z-0.2)-major z (W j) ≤ (∑ i,a i)-(q j+a j) := by
      have hh := (hb j).2.2
      rw [← ha] at hh
      linarith only [hh,he]
    apply le_trans (mul_le_mul_of_nonneg_left h3 (sub_nonneg.mpr hC.2.le))
    apply le_trans _ (mul_le_mul_of_nonneg_left (hb j).2.1 hC.1)
    linarith only [h1]
  exact (hpair j k (mem_erase.mp hk).1.symm).not_ge h2

end RA18.Adapt
