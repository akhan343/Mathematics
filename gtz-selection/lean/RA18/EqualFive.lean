module
public import RA18.EqualFace
@[expose] public section
/-! A complete set of contacts in every five-row rank-three equality. -/
open Matrix Finset
noncomputable section
namespace RA18.Equality
open Contact Complete Cuts
variable {ι : Type} [Fintype ι] [DecidableEq ι] {r k : ℕ}
variable {A : Frame ι r} {C : Frame ι k} {S : Finset ι} {w : ι → ℝ}

omit [DecidableEq ι] in
lemma Tree_nonzero (h : TreeForm A w S) (i : ι) : A i ≠ 0 := by
  obtain ⟨R,_,_,_,_,_,hb,_⟩ := h
  intro hi
  have he : (A * R⁻¹) i = 0 := by
    ext j; simp [Matrix.mul_apply,hi]
  have ht := (hb.ins i).1
  rw [he,zero_dotProduct] at ht
  exact zero_ne_one ht

local notation "V" => (Fin 2 → ℝ)
def perp (a : V) : V := ![-a 1,a 0]

lemma perp_ne {a : V} (ha : a ≠ 0) : perp a ≠ 0 := by
  intro h
  apply ha
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  simp [perp] at h0 h1
  funext i;fin_cases i <;> simp [h0,h1]

lemma perp_zero {a b x : V} (hx : x ≠ 0) (ha : a ⬝ᵥ x = 0) (hb : b ⬝ᵥ x = 0) :
    a ⬝ᵥ perp b = 0 := by
  simp [perp,dotProduct,Fin.sum_univ_succ] at ha hb ⊢
  by_cases h : x 0 = 0
  · have h1 : x 1 ≠ 0 := by
      intro h2;apply hx;funext i;fin_cases i <;> simp [h,h2]
    apply mul_right_cancel₀ h1
    linear_combination a 0 * (-hb) + b 0 * ha
  apply mul_right_cancel₀ h
  linear_combination a 1 * hb - b 1 * ha

lemma pair_inside {B : Frame ι 2} {i j : ι} (hp : Spanning B w) (hs : S.card=3)
    (hc : GoodDeletions B w S) (hi : i ∈ S) (hj : j ∈ S) (hn : i ≠ j) :
    Cuts.RowBasis B {i,j} := by
  have hk : (S \ {i,j}).Nonempty := card_pos.mp (by
    rw [card_sdiff_of_subset (show ({i,j} : Finset ι) ⊆ S from insert_subset hi (singleton_subset_iff.mpr hj)),hs,card_pair hn];decide)
  obtain ⟨k,hk⟩ := hk
  obtain ⟨hk,hnk⟩ := mem_sdiff.mp hk
  have he : S.erase k = {i,j} := by
    symm
    apply eq_of_subset_of_card_le
    · simp only [mem_insert,mem_singleton,not_or] at hnk
      exact insert_subset (mem_erase.mpr ⟨Ne.symm hnk.1,hi⟩) (singleton_subset_iff.mpr (mem_erase.mpr ⟨Ne.symm hnk.2,hj⟩))
    rw [card_erase_of_mem hk,card_pair hn,hs]
  have h := RowBasis.of_paid hp (show Paid B w (S.erase k) from hc k hk)
  rwa [he] at h

lemma singleton_line {B : Frame ι 2} (hp : Spanning B w) (hs : S.card=3)
    (hc : GoodDeletions B w S) (hb : ∀ i, B i ≠ 0) (hn : Fintype.card ι ≤ 5) :
    ∃ i, ∀ j, i ≠ j → Cuts.RowBasis B {i,j} := by
  by_contra! h
  have outside (i : S) : ∃ j : (↥(Sᶜ)), B i ⬝ᵥ perp (B j) = 0 := by
    obtain ⟨j,hij,hj⟩ := h i
    have ho : j ∉ S := fun he => hj (pair_inside hp hs hc i.property he hij)
    unfold Cuts.RowBasis at hj
    push Not at hj
    obtain ⟨x,hx,hx'⟩ := hj
    exact ⟨⟨j,mem_compl.mpr ho⟩,perp_zero hx (hx' i (by simp)) (hx' j (by simp))⟩
  choose f hf using outside
  have inj : Function.Injective f := by
    intro i j h
    by_contra hij
    obtain ⟨p,hp',hne⟩ := pair_inside hp hs hc i.property j.property
      (fun e => hij (Subtype.ext e)) _ (perp_ne (hb (f i)))
    rcases mem_insert.mp hp' with e|e
    · subst p;exact hne (hf i)
    · obtain rfl := mem_singleton.mp e
      rw [h] at hne;exact hne (hf j)
  have hcard := Fintype.card_le_of_injective f inj
  simp only [Fintype.card_coe,card_compl,hs] at hcard
  omega

theorem five (B : Frame ι 3) (hn : Fintype.card ι = 5) (hf : Feasible B w)
    (hw : ∀ i, 0 < w i) (hp : Spanning B w) :
    ∃ T : Finset ι, T.card = 4 ∧ GoodDeletions B w T := by
  obtain ⟨D,hD,ho⟩ := kernel_frame (k:=2) B hn.ge
  have hl := below_one hf.2.1 hw (by omega)
  have hf' := feasible_complement hn ho (full_of_spanning hp) hD hw hl hf
  have hp' := spanning (full_rescale D hD w hw hl) hw
  obtain ⟨U,hu,hc⟩ := plane _ hf' hp'
  obtain ⟨_,tr,_,hsharp⟩ := complete_all hf' hw hp' hu hc
  obtain ⟨i,hi⟩ := singleton_line hp' hu hc (Tree_nonzero tr) hn.le
  refine ⟨univ.erase i,by rw [card_erase_of_mem (mem_univ i),card_univ,hn],?_⟩
  intro j hj x
  have hne := (mem_erase.mp hj).1.symm
  have hgood : Paid (rescale D w) w {i,j} :=
    fun z => sub_nonneg.mp ((hsharp _ (card_pair hne) (hi j hne)).1 z)
  have h := paid_complement (card_pair hne) ho hD hw hl hgood x
  have he : ({i,j} : Finset ι)ᶜ = (univ.erase i).erase j := by
    ext l;simp [and_comm]
  rwa [he] at h

theorem short_three (B : Frame ι 3) {u : ι → ℝ} (hf : Feasible B w)
    (hp : Spanning B w) (h : Represents B w S u) (hs : S.card ≤ 5) :
    ∃ T : Finset ι, T.card = 4 ∧ GoodDeletions B w T := by
  by_cases hn : S.card ≤ 4
  · exact h.simple (by decide) hf hp hn
  obtain ⟨T,ht,hc⟩ := five _ (by rw [Fintype.card_coe];omega)
    (h.feasible hf) (fun i => h.1 _ i.property) (h.spanning hp)
  exact h.transfer ht hc

theorem sharp_three (B : Frame ι 3) {u : ι → ℝ} (hf : Feasible B w)
    (hw : ∀ i, 0 < w i) (hp : Spanning B w) (h : Represents B w S u) (hs : S.card ≤ 5) :
    mass w = 1 ∧ (∃ T : Finset ι, T.card = 4 ∧ TreeForm B w T) ∧
    (∀ L : Finset ι, Lines B L → L.card ≤ 5) ∧
    ∀ T : Finset ι, T.card = 3 → Cuts.RowBasis B T →
      Sharp (fun x => sample B T x - Contact.cost B w x) := by
  obtain ⟨T,ht,hc⟩ := short_three B hf hp h hs
  obtain ⟨hm,tr,hL,hq⟩ := complete_all hf hw hp ht hc
  exact ⟨hm,⟨T,ht,tr⟩,fun L h => by have := hL L h;omega,hq⟩

#print axioms five
#print axioms sharp_three
end RA18.Equality
