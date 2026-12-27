module
public import RA18.Aspect
public import RA18.Bound
@[expose] public section
/-! If failure occurs, all large dimensions fall into an exact dichotomy
by the least failing rank. Every failure in this regime has a grid certificate. -/
open Matrix
namespace RA18.Aspect
open RA18.Height
variable {r H k n m : ℕ}

def threshold (r H : ℕ) := 2*H*(4*H*(Higher.count r + 1)+2)
def start (r : ℕ) := threshold r (explicitHeight r)

lemma threshold_ge (hH : 4 ≤ H) (r : ℕ) : 8 ≤ threshold r H :=
  le_trans (show 8 ≤ 2*H by omega) (Nat.le_mul_of_pos_right _ (by omega))

lemma factor_two (hH : 0 < H) : ∃ j : ℕ, 2*H ≤ 2^j ∧ 2^j ≤ 4*H := by
  have he : ∃ j : ℕ, 2*H ≤ 2^j :=
    ⟨2*H, (Nat.lt_two_pow_self).le⟩
  let i := Nat.find he
  have hi : 2*H ≤ 2^i := Nat.find_spec he
  refine ⟨i,hi,?_⟩
  have hip : i ≠ 0 := by
    intro e
    rw [e,pow_zero] at hi
    omega
  have hh : ¬ 2*H ≤ 2^(i-1) := Nat.find_min he (show i-1 < i by omega)
  have hz : 2^i = 2^(i-1)*2 := by rw [← pow_succ,Nat.sub_add_cancel (by omega)]
  omega

lemma numeric {C X L q h : ℝ} (hc : 1 < C) (hh : 0 < h) (hl : 0 ≤ L)
    (hx : 2*h*(4*h*L+2) ≤ X) (hq : 2*h ≤ q) (hu : q ≤ 4*h)
    (hg : 1 ≤ (1 - C⁻¹)*h) :
    X + 2 < C * (X - X/(q+1) - q*L) := by
  have hp : 0 < C := by linarith
  have hh' : 0 < 2*h := by positivity
  have hx' : 0 < X := by
    apply lt_of_lt_of_le _ hx
    positivity
  have ha : X/(q+1) < X/(2*h) :=
    div_lt_div_of_pos_left hx' hh' (by linarith)
  have hb : q*L + 2 ≤ X/(2*h) := by
    rw [le_div_iff₀ hh',mul_comm]
    exact (mul_le_mul_of_nonneg_left (add_le_add_left (mul_le_mul_of_nonneg_right hu hl) 2)
      hh'.le).trans hx
  have he : X/(2*h) + X/(2*h) = X/h := by field_simp; ring
  have hs : X/h ≤ X*(1-C⁻¹) := by
    rw [div_le_iff₀ hh,mul_assoc]
    simpa using mul_le_mul_of_nonneg_left hg hx'.le
  have hm : X/(q+1) + q*L + 2 < X*(1-C⁻¹) := by linarith
  have ht := mul_lt_mul_of_pos_left hm hp
  rw [show C * (X*(1-C⁻¹)) = C*X-X by field_simp] at ht
  linarith

theorem large_gap (hr : 0 < r) (hp : HasPolynomial r H)
    (hc : 1 < ceilingSq r) (hk : r ≤ k) (hl : r ≤ n-k) (hn : threshold r H ≤ n) :
    (n:ℝ) + 2 < (t k n)^2 := by
  have hg := separation hp hc
  have hH : 0 < H := by
    by_contra! h
    norm_num [Nat.eq_zero_of_le_zero h] at hg
  obtain ⟨j,hj,hj'⟩ := factor_two hH
  refine lt_of_lt_of_le ?_ (universal hr hk hl j)
  apply numeric hc (by exact_mod_cast hH : (0:ℝ) < H) (by positivity) _ _ _ hg
  · unfold threshold at hn
    exact_mod_cast hn
  · exact_mod_cast hj
  · exact_mod_cast hj'

#print axioms large_gap

lemma test_of_gap (hk : 0 < k) (hkn : k < n) (hn : 8 ≤ n)
    (hg : (n:ℝ) + 2 < (t k n)^2) : Grid.test n k = true := by
  by_contra h
  apply hg.not_ge
  apply (t_sq_le_iff hk hkn _).mpr
  intro U ho
  have hf : ∃ e : Fin k ↪ Fin n, ∀ x, x ⬝ᵥ x ≤
      ((n:ℝ)+2) * ((rows U e *ᵥ x) ⬝ᵥ (rows U e *ᵥ x)) := by
    by_contra! he
    apply h
    apply (Grid.test_iff _ _).mpr
    refine ⟨_,(Grid.certificate hn hkn.le U ho ?_).1⟩
    intro e
    obtain ⟨x,hx⟩ := he e
    exact probe ho (by omega) e x hx
  obtain ⟨e,he⟩ := hf
  have hd : (rows U e).det ≠ 0 := by
    intro hz
    obtain ⟨x,hx,hz⟩ := exists_mulVec_eq_zero_iff.mpr hz
    specialize he x
    rw [hz,zero_dotProduct,mul_zero] at he
    exact (self_pos hx).not_ge he
  refine ⟨e,hd,fun y => ?_⟩
  simpa only [mulVec_mulVec,mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hd),one_mulVec]
    using he ((rows U e)⁻¹ *ᵥ y)

theorem propagate (hr : 0 < r) (hm : r < m) (h : ¬ statement m r)
    (hk : r ≤ k) (hl : r ≤ n-k) (hn : start r ≤ n) :
    (n:ℝ) + 2 < (t k n)^2 ∧ Grid.test n k = true := by
  have hc : 1 < ceilingSq r := lt_of_le_of_ne (ceiling_ge_one hr) (fun e =>
    h ((ceiling_iff hr).mp e.symm m hm))
  have hg := large_gap hr (polynomial_explicit hr) hc hk hl hn
  exact ⟨hg,test_of_gap (hr.trans_le hk) (by omega)
    ((threshold_ge (four_le_explicit r) r).trans hn) hg⟩


def badRank (r : ℕ) : Prop := 0 < r ∧ ∃ m, r < m ∧ ¬ statement m r

/-- There is no assumption that any particular rank fails. If any failure
exists, the entire strip between two fixed edge ranks eventually fails. -/
theorem dichotomy (h : ¬ Conjecture) :
    ∃ r : ℕ, badRank r ∧ (∀ k < r, ¬ badRank k) ∧
      ∀ n ≥ start r, ∀ k, 0 < k → k < n →
        (¬ statement n k ↔ r ≤ min k (n-k)) ∧
        (r ≤ min k (n-k) ↔ Grid.test n k = true) := by
  classical
  have he : ∃ r, badRank r := by
    unfold Conjecture at h
    push Not at h
    obtain ⟨m,r,hr,hm,h⟩ := h
    exact ⟨r,hr,m,hm,h⟩
  let r := Nat.find he
  have hr : badRank r := Nat.find_spec he
  refine ⟨r,hr,fun _ hu => Nat.find_min he hu,?_⟩
  intro n hn k hk hkn
  have h1 : ¬ statement n k → r ≤ min k (n-k) := by
    intro hf
    refine le_min (Nat.find_min' he (show badRank k from ⟨hk,n,hkn,hf⟩))
      (Nat.find_min' he (show badRank (n-k) from ⟨by omega,n,by omega,?_⟩))
    intro hd
    apply hf
    rw [← t_sq_le_n_iff hk hkn,t_complement hk hkn]
    exact (t_sq_le_n_iff (by omega) (by omega)).mpr hd
  have h2 : r ≤ min k (n-k) → Grid.test n k = true := by
    intro hh
    obtain ⟨hp,m,hm,hf⟩ := hr
    exact (propagate hp hm hf (le_min_iff.mp hh).1 (le_min_iff.mp hh).2 hn).2
  have h3 : Grid.test n k = true → ¬ statement n k := by
    intro ht
    obtain ⟨Z,hZ⟩ := (Grid.test_iff n k).mp ht
    exact Grid.sound (hk.trans hkn) hZ
  exact ⟨⟨h1,h3 ∘ h2⟩,⟨h2,h1 ∘ h3⟩⟩

#print axioms propagate
#print axioms dichotomy

end RA18.Aspect
