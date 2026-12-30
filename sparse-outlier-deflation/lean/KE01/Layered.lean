import KE01.Packed
import KE01.Peel

/-! Full cubic reference with a generated plan. The step rule is conservative
so that its horizon is determined by integer controls and comparisons. -/
noncomputable section
open Matrix Finset
namespace KE01.Cubic
variable {n l d k t : ℕ} {A : Mat n}

def layerSetup (p : Plan n l) (A : Mat n) :=
  2 * (∑ i, nnz (p.block A i)) + l + 3

/-- Compute both layer Grams, multiply twice and apply a concrete cubic
inverse. The charge for sum of squared norms includes all layers. -/
def layered (p : Plan n l) (A : Mat n) (b : Vec n) (d k t : ℕ) : Work (Vec n) :=
  if n ≤ 2*(l^2*d)*k then
    let u := invert A
    let v := dense u.val b
    ⟨v.val, u.ops + v.ops⟩
  else
    let w := collected p A d k
    let β := p.shift A d k
    let J := gram w.F
    let H := gram w.Gᵀ
    let K := invert (β • (1 : Mat w.r) + J.val * H.val)
    let y := solve A w.G (K.val * J.val) β⁻¹ b t
    ⟨y.val, layerSetup p A + J.ops + H.ops + w.r + 4*w.r^3 + K.ops + y.ops⟩

theorem aux_work (p : Plan n l) (hd : 1 ≤ d) (hl : 1 ≤ l)
    (hn : 1 ≤ n) (h : p.Valid A d) :
    layerSetup p A ≤ 3*(n*(l^2*d)^2)+3 := by
  have he (i : Fin l) : nnz (p.block A i) ≤ n*d := by
    rw [← nnz_trans]
    exact nnz_bound (h.2 i)
  have hh : l*d ≤ (l^2*d)^2 := by
    nlinarith [Nat.le_mul_of_pos_right (l*d) hl,
      Nat.le_mul_of_pos_right (l^2*d) (show 0 < l^2*d by positivity)]
  have hg := Nat.mul_le_mul_left n hh
  have ht : l ≤ n*(l^2*d)^2 :=
    (Nat.le_mul_of_pos_right _ hd).trans (hh.trans (Nat.le_mul_of_pos_left _ hn))
  have ha := sum_le_sum (s := univ) (fun i _ => he i)
  simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at ha
  unfold layerSetup
  linarith

theorem layered_spec {κ ε : ℝ} (p : Plan n l) (hn : 1 ≤ n)
    (hA : IsUnit A.det) (hd : 1 ≤ d) (hl : 1 ≤ l) (h : p.Valid A d)
    (hkn : k < n) (hk : 1 ≤ κ) (hκ : κ ≤ k)
    (htail : sv A k ≤ κ * sv A (n-1)) (he : 0 < ε) (he' : ε < 1/2)
    (b : Vec n) :
    let t := steps n (l^2*d) κ ε
    let y := layered p A b d k t
    len2 (A *ᵥ y.val - b) ≤ ε^2 * len2 b ∧
    y.ops ≤ 4 * total n (nnz A) (l^2*d) k t := by
  let D := l^2*d
  let t := steps n D κ ε
  have hD : 1 ≤ D := by unfold D; exact Nat.succ_le_of_lt (by positivity)
  have hw : l*d ≤ D := by unfold D; nlinarith [Nat.le_mul_of_pos_right (l*d) hl]
  dsimp only [layered]
  split
  next hsmall =>
    obtain ⟨hv,hu⟩ := invert_correct ((isUnit_iff_isUnit_det _).mpr hA)
    simp only [hv, hu, dense, dense_branch hA]
    refine ⟨mul_nonneg (sq_nonneg _) (len2_nonneg b), ?_⟩
    have hi := inverseCost_mono hsmall
    have hs := Nat.pow_le_pow_left hsmall 2
    dsimp only [total, workBound]
    omega
  next hlarge =>
    have hk1 : 1 ≤ k := by exact_mod_cast hk.trans hκ
    have hdn : D ≤ n := le_trans ((show D ≤ 2*D by omega).trans
      (Nat.le_mul_of_pos_right _ hk1)) (le_of_not_ge hlarge)
    have ht := steps_sufficient hD hdn hk (hκ.trans (Nat.cast_le.mpr hkn.le)) he he'
    have ht' : sufficient l d κ ε t := by
      simpa [sufficient, quality, D, t, mul_assoc] using ht
    let w := collected p A d k
    obtain ⟨hr,hfg,hF,hG⟩ := collected_spec p A d k hd h
    have hwidth : p.width A d k ≤ 2*D*k :=
      (p.width_bound A d k).trans (by nlinarith [Nat.mul_le_mul_right k hw])
    have hr' : w.r ≤ 2*D*k := hr.le.trans hwidth
    have hp := p.pos_shift A d k hA h (hwidth.trans_lt (lt_of_not_ge hlarge))
    obtain ⟨hf,xf⟩ := gram_spec w.F
    obtain ⟨hg,xg⟩ := gram_spec w.Gᵀ
    rw [transpose_transpose] at hg
    obtain ⟨hv,hi⟩ := invert_correct (core_isUnit w.F w.G hp)
    have hk' : coreMap (p.shift A d k) w.F w.G =
        (p.shift A d k • (1 : Mat w.r) + w.Fᵀ * w.F * (w.G * w.Gᵀ))⁻¹ * (w.Fᵀ * w.F) := rfl
    rw [hf, hg, xf, xg, hv, hi, ← hk', solve_ops, solve_spec hfg hp]
    constructor
    · have hq : 2 ≤ quality l d κ := by unfold quality; exact le_add_of_nonneg_right (by positivity)
      exact dual_bound_eps hA (shifted_gram_pos _ hp) (C := quality l d κ)
        (by linarith) (fun x => (p.sandwich A d k h htail x).1)
        (fun x => (p.sandwich A d k h htail x).2) b t (by linarith) he ht'
    · have hg' := nnz_bound hG
      rw [nnz_trans] at hg'
      have xu := hg'.trans (Nat.mul_le_mul_left n hw)
      have hcc : workBound n (nnz A) (nnz w.G) w.r t ≤
          workBound n (nnz A) (n*D) (2*D*k) t := by
        change nnz w.G ≤ n*D at xu
        unfold workBound
        gcongr
      have ha := (gramTerms_le hF).trans (Nat.mul_le_mul_left n (Nat.pow_le_pow_left hw 2))
      have hb := (gramTerms_le hG).trans (Nat.mul_le_mul_left n (Nat.pow_le_pow_left hw 2))
      have hc := aux_work p hd hl hn h
      have hi' := inverseCost_mono hr'
      have hsize : 4*w.r^3 ≤ inverseCost w.r := by
        unfold inverseCost; omega
      dsimp only [total, t, D, w] at *
      omega

end KE01.Cubic
