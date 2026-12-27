module
public import RA18.SplitPattern
@[expose] public section
/-! Pairwise compatibility of the equality splits in every rank. -/
open Matrix Finset
open scoped Classical
noncomputable section
namespace RA18.Cuts
open Contact Complete
variable {r : ℕ}
local notation "V" => (Fin r → ℝ)
variable {ι : Type} [Fintype ι] [DecidableEq ι] {A : Frame ι r} {S : Finset ι} {w : ι → ℝ}
variable {B C : Frame (↥S) r} {b : ↥S → ℝ}

lemma insertion_test (hf : Feasible A w) (he : IdentityGap A w S)
    (hs : S.card = r+1)
    {i j k l p q t : ι} (hi : i ∈ S) (hj : j ∈ S) (hk : k ∈ S) (hl : l ∈ S)
    (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l)
    (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l)
    (hp : p ∉ S) (hq : q ∉ S) (ht : t ∉ S)
    (hpq : p ≠ q) (hpt : p ≠ t) (hqt : q ≠ t) :
    ∃ x : V, x ≠ 0 ∧ x ⬝ᵥ x + (A p ⬝ᵥ x)^2 + (A q ⬝ᵥ x)^2 + (A t ⬝ᵥ x)^2 ≤
      (A i ⬝ᵥ x)^2+(A j ⬝ᵥ x)^2+(A k ⬝ᵥ x)^2+(A l ⬝ᵥ x)^2 := by
  have hj' : j ∈ S.erase i := by simp [hj,hij.symm]
  have hk' : k ∈ (S.erase i).erase j := by simp [hk,hik.symm,hjk.symm]
  have hl' : l ∈ ((S.erase i).erase j).erase k := by simp [hl,hil.symm,hjl.symm,hkl.symm]
  let L := (((S.erase i).erase j).erase k).erase l
  have hp' : p ∉ L := by simp [L,hp]
  have hq' : q ∉ insert p L := by simp [L,hq,hpq.symm]
  have ht' : t ∉ insert q (insert p L) := by simp [L,ht,hpt.symm,hqt.symm]
  have ha : (insert t (insert q (insert p L))).card = r := by
    rw [card_insert_of_notMem ht',card_insert_of_notMem hq',card_insert_of_notMem hp']
    unfold L
    have hn := card_pos.mpr ⟨l,hl'⟩
    rw [card_erase_of_mem hk',card_erase_of_mem hj',card_erase_of_mem hi,hs] at hn
    rw [card_erase_of_mem hl',card_erase_of_mem hk',card_erase_of_mem hj',card_erase_of_mem hi,hs]
    omega
  obtain ⟨x,hx,h⟩ := hf.2.2 ⟨_,ha⟩
  change sample A (insert t (insert q (insert p L))) x ≤ Contact.cost A w x at h
  have hv : (A t ⬝ᵥ x)^2 + ((A q ⬝ᵥ x)^2 + ((A p ⬝ᵥ x)^2 + sample A L x)) ≤
      Contact.cost A w x := by
    unfold sample at h
    rw [sum_insert ht',sum_insert hq',sum_insert hp'] at h
    exact h
  unfold L at hv
  refine ⟨x,hx,?_⟩
  linarith only [hv,he x,remove (A:=A) i hi x,remove (A:=A) j hj' x,
    remove (A:=A) k hk' x,remove (A:=A) l hl' x]

def Compatible (A : Frame ι r) (B : Frame (↥S) r) : Prop :=
  ∀ p q i j k l, Apart (coord B (A p)) i j k l → ¬ Apart (coord B (A q)) i k j l

lemma Base.compatible (D : Base A S B C b) (hw : ∀ a, 0 < w a)
    (he : IdentityGap A w S) (hf : Feasible A w) : Compatible A B := by
  intro p q i j k l hp hq
  obtain ⟨t,ht⟩ := D.third hw he hp hq
  have hij := ne_of_apply_ne _ hq.2.2
  have hik := ne_of_apply_ne _ hp.2.2
  have hil := ne_of_apply_ne (coord B (A p)) (show coord B (A p) i ≠ coord B (A p) l by
    rw [← hp.2.1];exact hp.2.2)
  have hjk := ne_of_apply_ne (coord B (A p)) (show coord B (A p) j ≠ coord B (A p) k by
    rw [← hp.1];exact hp.2.2)
  have hjl := ne_of_apply_ne (coord B (A p)) (show coord B (A p) j ≠ coord B (A p) l by
    rw [← hp.1,← hp.2.1];exact hp.2.2)
  have hkl := ne_of_apply_ne (coord B (A q)) (show coord B (A q) k ≠ coord B (A q) l by
    rw [← hq.1,← hq.2.1];exact hq.2.2)
  have hpq : p ≠ q := by rintro rfl;exact hq.2.2 hp.1
  have hpt : p ≠ t := by rintro rfl;exact ht.2.2 hp.1
  have hqt : q ≠ t := by rintro rfl;exact ht.2.2 (hq.1.trans ht.2.1.symm)
  have hs : S.card = r+1 := by simpa using D.simple.size
  obtain ⟨x,hx,h⟩ := insertion_test hf he hs i.property j.property k.property l.property
    (Subtype.val_injective.ne hij) (Subtype.val_injective.ne hik) (Subtype.val_injective.ne hil)
    (Subtype.val_injective.ne hjk) (Subtype.val_injective.ne hjl) (Subtype.val_injective.ne hkl)
    (D.outside hp hij hkl) (D.outside hq hik hjl) (D.outside ht hil hjk) hpq hpt hqt
  obtain ⟨y,hy,ey⟩ := D.pattern hp
  obtain ⟨v,hv,ev⟩ := D.pattern hq
  obtain ⟨u,hu,eu⟩ := D.pattern ht
  have hh := quartet (D.units i) (D.units j) (D.units k) (D.units l) hy hv hu x hx
  simp only [D.energy,ey,ev,eu] at hh
  exact hh.not_ge h

theorem compatible (hf : Feasible A w) (hw : ∀ i, 0 < w i)
    (hp : ∀ x, x ≠ 0 → 0 < Contact.cost A w x)
    (hs : S.card = r+1) (he : IdentityGap A w S) (hc : GoodDeletions A w S) :
    mass w = 1 ∧ ∃ B C b, Base A S B C b ∧ Compatible A B := by
  obtain ⟨hm,B,C,b,D⟩ := normalized_base hf hw hp hs he hc
  exact ⟨hm,B,C,b,D,D.compatible hw he hf⟩

#print axioms compatible
end RA18.Cuts
