module
public import RA18.Diagonal
@[expose] public section
/-! Optimal nonnegative mass in any rank. -/
open Finset Matrix Filter Topology
noncomputable section
namespace RA18
variable {ι : Type} [Fintype ι] {r : ℕ}

lemma replicate_scaled (h0 : 0 < r) (A : Frame ι r) (ha : full A) (hr : r < Fintype.card ι)
    (p : ι → ℕ) (hp : ∀ i, 0 < p i) :
    ∃ s : Finset ι, s.card ≤ r ∧ ∀ x, ∑ i, (p i : ℝ) * ((A *ᵥ x) i)^2 ≤
      ceilingSq r * (∑ i, (p i : ℝ)) * ∑ i ∈ s, ((A *ᵥ x) i)^2 := by
  let T := (i : ι) × Fin (p i)
  let n := Fintype.card T
  let E : Fin n ≃ T := (Fintype.equivFin T).symm
  let tag := fun i : Fin n => (E i).1
  have hc : n = ∑ i, p i := by simp [n,T,Fintype.card_sigma]
  have hn : r < n := by
    apply hr.trans_le
    rw [hc]
    simpa using sum_le_sum (s := univ) (fun i _ => (show 1 ≤ p i from hp i))
  let B := A.submatrix tag id
  have hb : full B := by
    intro x y hxy
    apply ha
    ext i
    have he : tag (E.symm ⟨i,⟨0,hp i⟩⟩) = i := by simp [tag]
    have eq := congrFun hxy (E.symm ⟨i,⟨0,hp i⟩⟩)
    change (A *ᵥ x) (tag _) = (A *ᵥ y) (tag _) at eq
    rwa [he] at eq
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
  obtain ⟨e,hx⟩ := pull_energy ((t_sq_le_iff h0 hn _).mp
    ((div_le_iff₀ hn').mp (normalized_le h0 hn))) B hb
  have he : (rows B e).det ≠ 0 := by
    intro hz
    obtain ⟨x,hx',heq⟩ := exists_mulVec_eq_zero_iff.mpr hz
    specialize hx x
    rw [heq,zero_dotProduct,mul_zero] at hx
    exact hx' (hb ((dotProduct_self_eq_zero.mp (le_antisymm hx (self_nn _))).trans
      (B.mulVec_zero).symm))
  have hi : Function.Injective (tag ∘ e) := by
    intro i j hij
    by_contra hne
    exact he (det_zero_of_row_eq hne (show rows B e i = rows B e j from congrArg A hij))
  let f : Fin r ↪ ι := ⟨tag ∘ e,hi⟩
  refine ⟨univ.map f,by simp,fun x => ?_⟩
  have eq : ∑ i, ((B *ᵥ x) i)^2 = ∑ i, (p i : ℝ) * ((A *ᵥ x) i)^2 := by
    refine (E.sum_comp (fun t => ((A *ᵥ x) t.1)^2)).trans ?_
    simp [T,Fintype.sum_sigma,nsmul_eq_mul]
  have hn' : (n:ℝ) = ∑ i, (p i : ℝ) := by exact_mod_cast hc
  rw [← eq,← hn',sum_map]
  simp only [sq]
  exact hx x

lemma weighted_of_ceiling (h0 : 0 < r) (A : Frame ι r) (ha : full A) (hr : r < Fintype.card ι)
    (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hs : ceilingSq r * (∑ i, w i) ≤ 1) : Weighted A w := by
  classical
  by_contra hn
  unfold Weighted at hn
  push Not at hn
  have eventuallyBad : ∀ᶠ k : ℕ in atTop, ∀ s : Finset ι, s.card ≤ r → ∃ x,
      ((k:ℝ) + Fintype.card ι) * (∑ i ∈ s, ((A *ᵥ x) i)^2) <
        (k:ℝ) * ∑ i, w i * ((A *ᵥ x) i)^2 := by
    rw [Filter.eventually_all]
    intro s
    by_cases ht : s.card ≤ r
    · obtain ⟨x,hx⟩ := hn s ht
      let L := ∑ i ∈ s, ((A *ᵥ x) i)^2
      let T := ∑ i, w i * ((A *ᵥ x) i)^2
      have he := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
        (eventually_gt_atTop ((Fintype.card ι:ℝ) * L / (T-L)))
      filter_upwards [he] with k hk
      refine fun _ => ⟨x,?_⟩
      change ((k:ℝ) + Fintype.card ι) * L < (k:ℝ) * T
      linarith [(div_lt_iff₀ (show 0 < T-L from sub_pos.mpr hx)).mp hk]
    exact Eventually.of_forall (fun _ he => (ht he).elim)
  obtain ⟨k,hk⟩ := eventuallyBad.exists
  have hp : 0 < ceilingSq r := zero_lt_one.trans_le (ceiling_ge_one h0)
  let p := fun i => ⌊(k:ℝ) * (ceilingSq r * w i)⌋₊ + 1
  obtain ⟨s,hs',he⟩ := replicate_scaled h0 A ha hr p (fun _ => Nat.succ_pos _)
  obtain ⟨x,hx⟩ := hk s hs'
  have hlow : ceilingSq r * ((k:ℝ) * ∑ i, w i * ((A *ᵥ x) i)^2) ≤
      ∑ i, (p i : ℝ) * ((A *ᵥ x) i)^2 := by
    rw [mul_sum,mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [mul_left_comm (ceilingSq r),← mul_assoc,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by simpa [p,mul_assoc] using (Nat.lt_floor_add_one
      ((k:ℝ)*(ceilingSq r*w i))).le) (sq_nonneg _)
  have hhigh : ∑ i, (p i : ℝ) ≤ (k:ℝ) + Fintype.card ι := by
    have hab (i) : (p i : ℝ) ≤ (k:ℝ)*(ceilingSq r*w i) + 1 := by
      simp only [p,Nat.cast_add,Nat.cast_one]
      exact add_le_add_left (Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hp.le (hw i)))) 1
    apply (sum_le_sum (s := univ) (fun i _ => hab i)).trans
    rw [sum_add_distrib,← mul_sum,← mul_sum,sum_const,card_univ,nsmul_eq_mul,mul_one]
    exact add_le_add_left (mul_le_of_le_one_right (Nat.cast_nonneg k) hs) _
  have he' := he x
  rw [mul_assoc] at he'
  exact hx.not_ge ((le_of_mul_le_mul_left (hlow.trans he') hp).trans
    (mul_le_mul_of_nonneg_right hhigh (sum_nonneg fun i _ => sq_nonneg _)))



open Higher

lemma mass_of_le (hr : 0 < r) {s : ℝ} (hs : 0 ≤ s)
    (hc : ceilingSq r * s ≤ 1) : Mass r s := by
  induction r,hr using Nat.le_induction with
  | base =>
    apply compression
    intro ι inst A hn w hw hm
    have hl : s ≤ 1 := (le_mul_of_one_le_left hs (ceiling_ge_one (r := 1) (by decide))).trans hc
    exact small A univ (by rw [card_univ]; exact hn.trans (by decide)) w
      (fun i _ => (hw i).le) (hm.trans hl)
  | succ r hr ih =>
    intro ι inst A w hw hm
    have hl : s ≤ 1 := (le_mul_of_one_le_left hs (ceiling_ge_one (Nat.succ_pos r))).trans hc
    by_cases h : r+1 < Fintype.card ι
    · by_cases ha : full A
      · exact weighted_of_ceiling (by omega) A ha h w hw
          ((mul_le_mul_of_nonneg_left hm (zero_le_one.trans (ceiling_ge_one (Nat.succ_pos r)))).trans hc)
      unfold full Function.Injective at ha
      push Not at ha
      obtain ⟨x,y,hxy,hne⟩ := ha
      have hz : A *ᵥ (x-y) = 0 := by rw [mulVec_sub,hxy,sub_self]
      obtain ⟨S,hS,he⟩ := dependent (ih
        ((mul_le_mul_of_nonneg_right (ceiling_mono hr (Nat.le_succ _)) hs).trans hc))
        A _ (sub_ne_zero.mpr hne) hz w hw hm
      exact ⟨S,by omega,he⟩
    exact small A univ (by rw [card_univ]; omega) w (fun i _ => hw i) (hm.trans hl)

lemma le_of_uniform_mass (hr : 0 < r) {s : ℝ} (hs : 0 < s)
    (h : ∀ n, r < n → ∀ U : Frame (Fin n) r, ortho U → Weighted U (fun _ => s/n)) :
    ceilingSq r * s ≤ 1 := by
  rw [← le_div_iff₀ hs]
  refine csSup_le (ratios_nonempty r) ?_
  rintro _ ⟨n,hn,rfl⟩
  change r < n at hn
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
  unfold normalizedSq
  rw [div_le_iff₀ hn',one_div,inv_mul_eq_div]
  apply (t_sq_le_iff hr hn _).mpr
  intro U ho
  obtain ⟨S,hS,hx⟩ := h n hn U ho
  have hcap : Captures (signals U) r (s/n) :=
    ⟨S,hS,fun x => by rw [mul_sum]; exact hx x⟩
  obtain ⟨e,he⟩ := matrix_capture ho (by simpa using hn.le) hcap
  have hf (x) : x ⬝ᵥ x ≤ (n:ℝ)/s * ((rows U e *ᵥ x) ⬝ᵥ (rows U e *ᵥ x)) := by
    have h' : s/n * (x ⬝ᵥ x) ≤ ((rows U e *ᵥ x) ⬝ᵥ (rows U e *ᵥ x)) := he x
    field_simp at h' ⊢
    linarith
  have hd : (rows U e).det ≠ 0 := by
    intro hz
    obtain ⟨x,hx,hz⟩ := exists_mulVec_eq_zero_iff.mpr hz
    specialize hf x
    rw [hz,zero_dotProduct,mul_zero] at hf
    exact (self_pos hx).not_ge hf
  refine ⟨e,hd,fun y => ?_⟩
  simpa only [mulVec_mulVec,mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hd),one_mulVec]
    using hf ((rows U e)⁻¹ *ᵥ y)

theorem mass_iff (hr : 0 < r) {s : ℝ} (hs : 0 ≤ s) :
    Mass r s ↔ ceilingSq r * s ≤ 1 := by
  refine ⟨fun h => ?_,mass_of_le hr hs⟩
  rcases hs.eq_or_lt with e|e
  · simp [← e]
  apply le_of_uniform_mass hr e
  intro n hn U _
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
  exact h U _ (fun _ => by positivity)
    (by rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_div_cancel₀ _ hn'.ne'])

theorem mass_one_iff (hr : 0 < r) :
    Mass r 1 ↔ ∀ n, r < n → statement n r := by
  rw [mass_iff hr zero_le_one,mul_one,← ceiling_iff hr]
  exact ⟨fun h => le_antisymm h (ceiling_ge_one hr),fun h => h.le⟩

#print axioms mass_iff
#print axioms mass_one_iff
end RA18

