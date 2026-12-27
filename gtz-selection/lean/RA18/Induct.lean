module
public import RA18.SpectrumSum
public import RA18.Derivative
public import RA18.Cauchy
public import RA18.QR
@[expose] public section
/-! Carry the rank-three estimate to every larger rank, keeping the
gain from the mass removed by each contraction. -/
open Matrix Finset
noncomputable section
namespace RA18.Volume
variable {ι : Type} [Fintype ι] [DecidableEq ι] {r : ℕ}

theorem laws : Laws ι r :=
  ⟨pmass_hereditary,pmass_marginal,fun A S z _ => sample_expansion A S z⟩

omit [Fintype ι] in
lemma kills (A : Frame ι (r+1)) (B : Frame ι r) (i : ι) (hi : A i ≠ 0)
    (hc : Contracts A B i) (j : ι) (hj : A j = 0) : B j = 0 := by
  have hn : i ≠ j := by rintro rfl; contradiction
  have h0 : (rowGram A (insert i {j})).det = 0 := by
    apply det_eq_zero_of_row_eq_zero (⟨j,by simp⟩ : (insert i {j} : Finset ι))
    intro k
    simp [rowGram,Matrix.mul_apply,show ∀ l, A j l = 0 from fun l => congrFun hj l]
  rw [hc.2 _ (by simp [hn])] at h0
  have hh := (mul_eq_zero.mp h0).resolve_left (self_pos hi).ne'
  let e : Unique (↥({j} : Finset ι)) := ⟨⟨⟨j,by simp⟩⟩,fun k => Subtype.ext (mem_singleton.mp k.property)⟩
  rw [det_unique] at hh
  exact dotProduct_self_eq_zero.mp hh

def Budget (d : ι → ℝ) (L : Finset ι) (r : ℕ) (b : ℝ) : Prop :=
  ∀ T ⊆ L, T.card = r - 3 → ∑ i ∈ L \ T, d i ≤ b

def BaseCase (ι : Type) [Fintype ι] [DecidableEq ι] : Prop :=
  ∀ (A : Frame ι 3) (d : ι → ℝ), isotropic A d → (∀ i, 0 < d i) →
    ∀ L : Finset ι, (∀ i, i ∉ L → A i = 0) →
    ∀ x : ℝ, 0 ≤ x → x * (∑ i ∈ L, d i) ≤ 7/8 → 0 < poly A d x

omit [Fintype ι] in
lemma budget_step {L : Finset ι} {d : ι → ℝ} {b : ℝ} (hr : 3 ≤ r)
    (h : Budget d L (r+1) b) {i} (hi : i ∈ L) : Budget d (L.erase i) r b := by
  intro T ht hc
  have hn : i ∉ T := fun hiT => notMem_erase _ _ (ht hiT)
  have he : L.erase i \ T = L \ insert i T := by
    ext j
    simp
    tauto
  rw [he]
  exact h _ (insert_subset hi (ht.trans (erase_subset _ _))) (by rw [card_insert_of_notMem hn]; omega)

def cut (r : ℕ) (b : ℝ) : ℝ := 21 / (8 * r * b)

theorem propagate (base3 : BaseCase ι) (d : ι → ℝ) (hd : ∀ i, 0 < d i)
    (b : ℝ) (hb : 0 < b) (hr : 3 ≤ r)
    (A : Frame ι r) (ha : isotropic A d)
    (L : Finset ι) (hl : ∀ i, i ∉ L → A i = 0) (hs : Budget d L r b) :
    ∀ x : ℝ, x ≤ cut r b → 0 < poly A d x := by
  induction r, hr using Nat.le_induction generalizing L with
  | base =>
    intro x hx
    rcases lt_or_ge x 0 with h|h
    · exact poly_left laws _ _ ha hd _ h.le
    apply base3 A d ha hd L hl x h
    have hsum := hs ∅ (empty_subset L) rfl
    rw [sdiff_empty] at hsum
    apply (mul_le_mul_of_nonneg_left hsum h).trans
    unfold cut at hx
    norm_num at hx
    rw [le_div_iff₀ (by positivity)] at hx
    linarith
  | succ r hr ih =>
    have hz : ((↑(r+1):ℝ)-1) / ↑(r+1) * cut r b = cut (r+1) b := by
      unfold cut
      have h : 0 < (r:ℝ) := by exact_mod_cast (by omega : 0 < r)
      push_cast
      field_simp
      ring
    rw [← hz]
    apply derivative_transfer (r+1) (by omega) (coeff A d) (cut r b)
      (poly_rooted laws A d ha hd) (poly_left laws A d ha hd)
    intro x _ hx
    refine lower_pos A d hd ha x ?_ (contraction ι r)
    intro i hi B hB hc
    have hmem : i ∈ L := by by_contra h; exact hi (hl i h)
    refine ih B hB (L.erase i) ?_ (budget_step hr hs hmem) x hx
    intro j hj
    by_cases he : j = i
    · exact he.symm ▸ hc.1
    exact kills A B i hi hc j (hl j (fun hm => hj (mem_erase.mpr ⟨he,hm⟩)))

theorem select (base3 : BaseCase ι) (d : ι → ℝ) (hd : ∀ i, 0 < d i)
    (b : ℝ) (hb : 0 < b) (hr : 3 ≤ r)
    (A : Frame ι r) (ha : isotropic A d) (hs : Budget d univ r b) :
    ∃ S : Finset ι, S.card = r ∧
      (realGram A S - cut r b • (1 : Matrix (Fin r) (Fin r) ℝ)).PosDef := by
  have hcut : 0 < cut r b := by
    have : 0 < r := by omega
    unfold cut
    positivity
  have hp (x : ℝ) (hx : x ∈ Set.Icc (-1:ℝ) (cut r b)) :
      0 < (profile A d x).re := by
    rw [profile_real laws _ _ ha,Complex.ofReal_re]
    exact propagate base3 d hd b hb hr A ha univ (by simp) hs x hx.2
  obtain ⟨S,hS,_,h⟩ := Volume.delete A _ (pmass_nn A d (fun i => (hd i).le))
    (pmass_hereditary A d hd) univ _ (by linarith : -1 < cut r b) hp
  exact ⟨S,(mem_powersetCard.mp hS).2,h⟩

#print axioms propagate
#print axioms select
end RA18.Volume
