module
public import RA18.SwitchCount
@[expose] public section
/-! Cardinal consequence and a strengthened finite reduction for real GTZ. -/
open Matrix Finset Filter Topology
open scoped Classical
noncomputable section
namespace RA18.Contact
variable {n r : ℕ} {A : Frame (Fin n) r} {w : Fin n → ℝ}

def degree (A : Frame (Fin n) r) (w : Fin n → ℝ) (i : Fin n) :=
  ∑ S : Hit A w, if i ∈ S.val.val then (1:ℕ) else 0

lemma exchange_out (T : Finset (Fin n)) :
    ∑ S : Hit A w, (S.val.val \ T).card = ∑ i ∈ Tᶜ, degree A w i := by
  unfold degree
  rw [sum_comm]
  apply sum_congr rfl
  intro S _
  rw [← sum_filter,sum_const,smul_eq_mul,mul_one]
  congr 1
  ext; simp [and_comm]

lemma exchange_in (T : Choice (Fin n) r) :
    ∑ S : Hit A w, (S.val.val \ T.val).card =
      ∑ i ∈ T.val, (Fintype.card (Hit A w) - degree A w i) := by
  have he (i : Fin n) : Fintype.card (Hit A w) - degree A w i =
      ∑ S : Hit A w, if i ∉ S.val.val then (1:ℕ) else 0 := by
    unfold degree
    simp only [← sum_filter,sum_const,smul_eq_mul,mul_one]
    have hh := card_filter_add_card_filter_not (s := univ (α := Hit A w))
      (fun S => i ∈ S.val.val)
    rw [card_univ] at hh
    omega
  simp_rw [he]
  rw [sum_comm]
  apply sum_congr rfl
  intro S _
  rw [card_sdiff_eq_card_sdiff_iff.mpr (S.val.property.trans T.property.symm),
    ← sum_filter,sum_const,smul_eq_mul,mul_one]
  congr 1
  ext; simp

theorem Extremal.many (h : Extremal A w) (hr : r ≤ n) :
    n + 2 ≤ Fintype.card (Hit A w) := by
  by_contra! hn
  let H := univ.filter (fun i => r < degree A w i)
  rcases le_total r H.card with h1 | h1
  · obtain ⟨T,hT,ht⟩ := exists_subset_card_eq h1
    have hu := h.switches ⟨T,ht⟩
    rw [exchange_in] at hu
    have hx : ∑ i ∈ T, (Fintype.card (Hit A w) - degree A w i) ≤ ∑ _i ∈ T, (n-r) := by
      apply sum_le_sum
      intro i hi
      have hj : r < degree A w i := (mem_filter.mp (hT hi)).2
      omega
    simp only [sum_const,smul_eq_mul,ht] at hx
    exact Nat.not_succ_le_self _ (hu.trans hx)
  obtain ⟨T,hT,_,ht⟩ := exists_subsuperset_card_eq (subset_univ H) h1
    (show r ≤ (univ : Finset (Fin n)).card by simpa using hr)
  have hu := h.switches ⟨T,ht⟩
  rw [exchange_out] at hu
  have hx : ∑ i ∈ Tᶜ, degree A w i ≤ ∑ _i ∈ Tᶜ, r := by
    apply sum_le_sum
    intro i hi
    by_contra! hj
    exact (mem_compl.mp hi) (hT (mem_filter.mpr ⟨mem_univ i,hj⟩))
  simp only [sum_const,smul_eq_mul,card_compl,Fintype.card_fin,ht,Nat.mul_comm _ r] at hx
  exact Nat.not_succ_le_self _ (hu.trans hx)

def SwitchObstruction (R n : ℕ) : Prop :=
  ∃ r, 3 ≤ r ∧ r ≤ R ∧ 2*r ≤ n ∧ n ≤ (r+1).choose 2 ∧
    ∃ (A : Frame (Fin n) r) (w : Fin n → ℝ), Extremal A w ∧
      n+2 ≤ Fintype.card (Hit A w) ∧
      ∀ T : Choice (Fin n) r, r*(n-r)+1 ≤ ∑ S : Hit A w, (S.val.val \ T.val).card

theorem switch_band_iff (R : ℕ) :
    Band R ↔ ∀ n, n ≤ (R+1).choose 2 → ¬ SwitchObstruction R n := by
  constructor
  · rintro h n _ ⟨r,hr,hb,hd,_,A,w,ha,_⟩
    obtain ⟨u,hu,hs,hn⟩ := increase (by omega) (normalized ha.rank)
      (normalizedFeasible ha.rank ha.ok) ha.small
    exact hn (weighted_of_uniform _ (ortho_full (normalized ha.rank)) (by rw [Fintype.card_fin]; omega)
      (fun m hm => h m r (by omega) hm (by omega)) u (fun i => (hu i).le) hs.le)
  intro h
  by_contra hn
  obtain ⟨m,s,hs,hb,hd,hl,B,u,he⟩ := extremal_band hn
  exact h m (hl.trans (Nat.choose_le_choose 2 (Nat.add_le_add_right hb 1)))
    ⟨s,hs,hb,hd,hl,B,u,he,he.many (by omega),he.switches⟩

theorem switch_three : Band 3 ↔ ¬ SwitchObstruction 3 6 := by
  rw [switch_band_iff]
  constructor
  · exact fun h => h 6 (by decide)
  intro h m hm hp
  have hl : 6 ≤ m := by
    obtain ⟨r,hr,_,hd,_⟩ := hp
    omega
  have he : m = 6 := le_antisymm (hm.trans (by decide)) hl
  exact h (he ▸ hp)

#print axioms Extremal.many
#print axioms switch_band_iff
#print axioms switch_three
end RA18.Contact
