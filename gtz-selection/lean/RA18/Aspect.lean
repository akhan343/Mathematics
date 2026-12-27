module
public import RA18.Diagonal
public import RA18.Height
@[expose] public section
/-! A hypothetical GTZ failure is visible asymptotically in every aspect
ratio as soon as both the rank and corank tend to infinity. -/
open Matrix Finset Filter Topology
noncomputable section
namespace RA18
variable {r m n k l s : ℕ}

theorem t_repeat (hr : 0 < r) (hm : r < m) (hs : 0 < s) :
    (s:ℝ) * (t r m)^2 ≤ (t r (s*m))^2 := by
  let n := s*m
  have hn : r < n := hm.trans_le (Nat.le_mul_of_pos_left m hs)
  let c : ℝ := s
  have hc : 0 < c := by unfold c; exact_mod_cast hs
  rw [mul_comm,← le_div_iff₀ hc]
  apply (t_sq_le_iff hr hm _).mpr
  intro U ho
  let E : Fin n ≃ Fin s × Fin m := finProdFinEquiv.symm
  let f := fun i => (E i).2
  have hf (x) : c * (x ⬝ᵥ x) ≤ ∑ i, ((U *ᵥ x) (f i))^2 := by
    refine le_of_eq ?_
    rw [← norm_eq ho x]
    change _ = ∑ i, (fun j : Fin s × Fin m => ((U *ᵥ x) j.2)^2) (E i)
    rw [Equiv.sum_comp E (fun j : Fin s × Fin m => ((U *ᵥ x) j.2)^2),Fintype.sum_prod_type]
    simp [dotProduct,c,sq]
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


namespace Aspect

def F (k l : ℕ) := (t k (k+l))^2

lemma symm (hk : 0 < k) (hl : 0 < l) : F k l = F l k := by
  unfold F
  rw [t_complement hk (show k < k+l by omega),Nat.add_sub_cancel_left,add_comm k]

lemma raise {a b : ℕ} (hk : 0 < k) (hl : 0 < l) (ha : k ≤ a) (hb : l ≤ b) :
    F k l ≤ F a b := by
  have h := t_pad hk (show k < k+l by omega) ha
  rw [Nat.add_sub_cancel_left, add_comm l] at h
  exact h.trans (t_mono (by omega) (by omega) (by omega))

lemma double (hk : 0 < k) (hl : 0 < l) : 2 * F k l ≤ F k (k+2*l) := by
  have h := t_repeat hk (show k < k+l by omega) (show 0 < 2 by omega)
  rw [show 2*(k+l) = k+(k+2*l) by omega,Nat.cast_ofNat] at h
  exact h

lemma base (hr : 0 < r) (hk : r ≤ k) (hl : 0 < l) :
    ceilingSq r * ((l:ℝ) + r + 1 - Higher.count r) ≤ F k l := by
  have h := ceiling_embed hr hk (show k < k+l by omega)
  rw [Nat.cast_add,add_sub_cancel_left] at h
  exact h


lemma double_left (hk : 0 < k) (hl : 0 < l) : 2 * F k l ≤ F (2*k+l) l := by
  rw [symm hk hl,symm (show 0 < 2*k+l by omega) hl,add_comm (2*k)]
  exact double hl hk

lemma tile (hr : 0 < r) (hm : r < m) (j : ℕ) (hk : r ≤ k)
    (hl : m - r ≤ l) (ht : (2^j+1)*m ≤ k+l) :
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ a ≤ k ∧ b ≤ l ∧ a + b = 2^j*m ∧
      (2:ℝ)^j * (t r m)^2 ≤ F a b := by
  induction j generalizing k l with
  | zero =>
    refine ⟨r,m-r,hr,by omega,hk,hl,by simp [Nat.add_sub_of_le hm.le],?_⟩
    simp [F,Nat.add_sub_of_le hm.le]
  | succ j ih =>
    rw [pow_succ,add_mul,one_mul,mul_right_comm (2^j)] at ht
    rw [pow_succ,mul_right_comm (2^j),pow_succ,mul_comm ((2:ℝ)^j),mul_assoc (2:ℝ)]
    by_cases hx : r + 2^j*m ≤ k
    · obtain ⟨a,b,ha,hb,hak,hbl,he,hf⟩ := ih (k := k-2^j*m) (by omega) hl
        (by rw [add_mul,one_mul]; omega)
      refine ⟨2*a+b,b,by omega,hb,by omega,hbl,by omega,?_⟩
      exact (mul_le_mul_of_nonneg_left hf (by norm_num : (0:ℝ) ≤ 2)).trans
        (double_left ha hb)
    obtain ⟨a,b,ha,hb,hak,hbl,he,hf⟩ := ih (l := l-2^j*m) hk (by omega)
      (by rw [add_mul,one_mul]; omega)
    refine ⟨a,a+2*b,ha,by omega,hak,by omega,by omega,?_⟩
    exact (mul_le_mul_of_nonneg_left hf (by norm_num : (0:ℝ) ≤ 2)).trans (double ha hb)

lemma transfer (hr : 0 < r) (hm : r < m) (j : ℕ) (hk : r ≤ k)
    (hl : r ≤ l) (ht : (2^j+1)*m ≤ k+l) :
    (2:ℝ)^j * (t r m)^2 ≤ F k l := by
  have ht' := ht
  rw [add_mul,one_mul] at ht'
  have hh := Nat.le_mul_of_pos_left m (show (0:ℕ) < 2^j by positivity)
  by_cases hb : m-r ≤ l
  · obtain ⟨a,b,ha,hb,hak,hbl,_,hf⟩ := tile hr hm j hk hb ht
    exact hf.trans (raise ha hb hak hbl)
  rw [symm (hr.trans_le hk) (hr.trans_le hl)]
  rw [add_comm k] at ht
  obtain ⟨a,b,ha,hb,hal,hbk,_,hf⟩ := tile hr hm j hl (by omega) ht
  exact hf.trans (raise ha hb hal hbk)

#print axioms transfer


lemma coarse (hr : 0 < r) (j : ℕ) (hk : r ≤ k) (hl : r ≤ l)
    (ht : (2^j+1)*m ≤ k+l) :
    ceilingSq r * ((2:ℝ)^j * (m - (Higher.count r:ℝ))) ≤ F k l := by
  have hc := zero_le_one.trans (ceiling_ge_one hr)
  by_cases h : r < m
  · refine le_trans ?_ (transfer hr h j hk hl ht)
    rw [mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    linarith [(finite_error hr h).2]
  have hm : (m:ℝ) ≤ Higher.count r := by
    exact_mod_cast (Nat.le_of_not_lt h).trans (Height.rank_le_count r)
  exact (mul_nonpos_of_nonneg_of_nonpos hc
    (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr hm))).trans (sq_nonneg _)

theorem universal (hr : 0 < r) (hk : r ≤ k) (hl : r ≤ n-k) (j : ℕ) :
    ceilingSq r * ((n:ℝ) - n/((2:ℝ)^j+1) - (2:ℝ)^j * (Higher.count r + 1)) ≤
      (t k n)^2 := by
  have hn : k ≤ n := by omega
  let m := n / (2^j+1)
  have h1 : (2^j+1)*m ≤ n := Nat.mul_div_le n _
  have h2 : n < (2^j+1)*(m+1) := Nat.lt_mul_div_succ _ (by positivity)
  have h3 : (n:ℝ) < ((2:ℝ)^j+1)*(m+1) := by exact_mod_cast h2
  have h4 := coarse hr j hk hl (m := m) (by omega)
  rw [F,Nat.add_sub_of_le hn] at h4
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (zero_le_one.trans (ceiling_ge_one hr))) h4
  have hq : 0 < (2:ℝ)^j := by positivity
  have h : (n:ℝ)/((2:ℝ)^j+1) ≤ m+1 := by
    rw [div_le_iff₀ (by positivity),mul_comm]
    exact h3.le
  have he : (n:ℝ) - n/((2:ℝ)^j+1) = (2:ℝ)^j * (n/((2:ℝ)^j+1)) := by
    field_simp
    ring
  rw [he]
  linarith [mul_le_mul_of_nonneg_left h hq.le]

#print axioms universal


/-- Uniform even at the two endpoints of the rank interval. -/
theorem eventually_uniform (hr : 0 < r) {c : ℝ} (hc : c < ceilingSq r) :
    ∀ᶠ n : ℕ in atTop, ∀ k, r ≤ k → r ≤ n-k → c < normalizedSq k n := by
  obtain ⟨j,hj⟩ := pow_unbounded_of_one_lt (ceilingSq r / (ceilingSq r - c))
    (by norm_num : (1:ℝ) < 2)
  have hq : (0:ℝ) < 2^j + 1 := by positivity
  have hle : c < ceilingSq r * (1 - 1/((2:ℝ)^j+1)) := by
    have h := (div_lt_iff₀ (sub_pos.mpr hc)).mp (lt_trans hj (lt_add_one _))
    rw [mul_sub,mul_one,mul_one_div,lt_sub_comm,div_lt_iff₀ hq]
    linarith
  let M := (2:ℝ)^j * (Higher.count r + 1)
  have hlim : Tendsto (fun n : ℕ => ceilingSq r * (1 - 1/((2:ℝ)^j+1) - M / n))
      atTop (𝓝 (ceilingSq r * (1 - 1/((2:ℝ)^j+1)))) := by
    simpa using (tendsto_const_nhds (x := 1 - 1/((2:ℝ)^j+1)) |>.sub
      ((tendsto_const_nhds (x := M)).div_atTop
        (tendsto_natCast_atTop_atTop (R := ℝ)))).const_mul (ceilingSq r)
  filter_upwards [hlim.eventually (eventually_gt_nhds hle), eventually_gt_atTop 0] with n h hn
  intro k hk hl
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  refine lt_of_lt_of_le h ?_
  rw [normalizedSq,le_div_iff₀ hn']
  change ceilingSq r * (1 - 1/((2:ℝ)^j+1) - M/n) * n ≤ _
  rw [mul_assoc,sub_mul,sub_mul,one_mul,div_mul_cancel₀ _ hn'.ne',div_mul_eq_mul_div,one_mul]
  exact universal hr hk hl j


theorem any_sequence {d N : ℕ → ℕ} (hd : Tendsto d atTop atTop)
    (hl : Tendsto (fun i => N i - d i) atTop atTop) (C : ℝ) :
    (∀ n r : ℕ, 0 < r → r < n → normalizedSq r n ≤ C) ↔
      ∀ ε : ℝ, 0 < ε → ∃ᶠ i in atTop, normalizedSq (d i) (N i) ≤ C + ε := by
  constructor
  · intro h ε hε
    apply Eventually.frequently
    filter_upwards [hd.eventually_gt_atTop 0,hl.eventually_gt_atTop 0] with i hi hn
    exact (h _ _ hi (Nat.lt_of_sub_pos hn)).trans (le_add_of_nonneg_right hε.le)
  intro h n r hr hn
  by_contra! hh
  obtain ⟨c,hc,hc'⟩ := exists_between (hh.trans_le (normalized_le hr hn))
  have hN : Tendsto N atTop atTop := tendsto_atTop_mono
    (fun i => Nat.sub_le (N i) (d i)) hl
  apply h (c-C) (sub_pos.mpr hc)
  filter_upwards [hN.eventually (eventually_uniform hr hc'),hd.eventually_ge_atTop r,
    hl.eventually_ge_atTop r] with i hi hk hl'
  exact not_le.mpr (by linarith [hi _ hk hl'])

theorem balanced_iff : Conjecture ↔
    ∀ ε : ℝ, 0 < ε → ∃ᶠ j : ℕ in atTop, normalizedSq j (2*j) ≤ 1 + ε := by
  have he : (fun i : ℕ => 2*i-i) = id := funext (by intro i; simp [two_mul])
  have ht : Tendsto (fun i : ℕ => 2*i-i) atTop atTop := by rw [he]; exact tendsto_id
  rw [← any_sequence (d := fun i => i) (N := fun i => 2*i) tendsto_id ht 1]
  refine ⟨fun h n k hk hn => ?_,fun h n k hk hn => ?_⟩
  · rw [normalizedSq,div_le_iff₀ (show (0:ℝ) < n by exact_mod_cast (by omega : 0 < n)),one_mul]
    exact (t_sq_le_n_iff hk hn).mpr (h n k hk hn)
  · have hh := h n k hk hn
    rw [normalizedSq,div_le_iff₀ (show (0:ℝ) < n by exact_mod_cast (by omega : 0 < n)),one_mul] at hh
    exact (t_sq_le_n_iff hk hn).mp hh

#print axioms eventually_uniform
#print axioms any_sequence
#print axioms balanced_iff


theorem balanced (hr : 0 < r) (hk : 2*r < k) :
    2 * (t r (k-r))^2 ≤ (t k (2*k))^2 := by
  let a := k - r - r
  have ha : 0 < a := by omega
  have hh := (double ha hr).trans
    (raise (k := a) (l := a+2*r) (a := k) (b := k) ha (by omega) (by omega) (by omega))
  rw [symm ha hr,F,F,show r + a = k-r by omega,← two_mul] at hh
  exact hh

theorem balanced_lower (hr : 0 < r) (hk : 2*r < k) :
    2 * ceilingSq r * ((k:ℝ)-r+1-Higher.count r) ≤ (t k (2*k))^2 := by
  have h := (finite_error hr (show r < k-r by omega)).2
  rw [Nat.cast_sub (by omega : r ≤ k)] at h
  linarith [balanced hr hk]

#print axioms balanced
#print axioms balanced_lower

end Aspect
end RA18
