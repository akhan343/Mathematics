module

public import MF31.Fine

@[expose] public section
namespace MF31.Cube
noncomputable section
open Function
open CharTwo
variable {m : ℕ}

def active (c : Cell m) := Finset.univ.filter (fun i => (c i).1 ≠ (c i).2)
@[simp] theorem active_iff {c : Cell m} {i : Axis m} :
    i ∈ active c ↔ (c i).1 ≠ (c i).2 := by simp [active]
def Cross (x : Seg) := x.1 < 0 ∧ 0 < x.2
def Prefix (k : ℕ) (c : Cell m) := ∀ j : Axis m, j.val < k → Cross (c j)
open scoped Classical in
def profile (i : Axis m) (c : Cell m) : Bit := if Prefix i.val c ∧ 0 < (c i).1 then 1 else 0

variable {c : Cell m} {i j : Axis m} {g : Seg → Seg}

theorem active_face (c : Cell m) (i : Axis m) (hg : Face g) :
    active (tr i g c) = (active c).erase i := by
  ext j
  by_cases h : j = i
  · subst j; rcases hg with rfl|rfl <;> simp [lo,hi]
  · simp [h]

theorem active_cut (hc : Inside c) (i : Axis m) (hg : Cut g) :
    active (tr i g c) ⊆ active c := by
  intro j hj
  rw [active_iff] at *
  obtain ⟨a,b,d⟩ := part_tr hc hg i j
  exact fun he => hj (by linarith)

theorem Prefix.fixed (h : Prefix i.val c) (ha : (active c).card ≤ i.val) :
    (c i).1 = (c i).2 := by
  have hs : Finset.Iio i ⊆ active c := by
    intro j hj
    have e := h j (show j < i from Finset.mem_Iio.mp hj)
    exact active_iff.mpr (ne_of_lt (e.1.trans e.2))
  have eq := Finset.eq_of_subset_of_card_le hs (by rwa [Fin.card_Iio])
  by_contra hh
  have := active_iff.mpr hh
  rw [← eq] at this
  simp at this

theorem pref_tr (h : i.val ≤ j.val) (c : Cell m) (g : Seg → Seg) :
    Prefix i.val (tr j g c) ↔ Prefix i.val c := by
  have e (a : Axis m) (ha : a.val < i.val) : tr j g c a = c a :=
    tr_other (ne_of_lt (show a < j from ha.trans_le h)) _ _
  unfold Prefix
  exact ⟨fun hh a ha => (e a ha) ▸ hh a ha, fun hh a ha => by rw [e a ha]; exact hh a ha⟩

theorem profile_off (h : i ≠ j) (c : Cell m) :
    d j (profile i) c = 0 := by
  classical
  rcases lt_or_gt_of_ne h with hl|hl
  · simp only [d,profile,pref_tr (i:=i) (j:=j) (le_of_lt hl),tr_other h,CharTwo.add_self_eq_zero]
  have hn (g : Seg → Seg) (hg : Face g) : ¬ Prefix i.val (tr j g c) := by
    intro hp
    have hj := hp j hl
    rcases hg with rfl|rfl <;> simp only [tr_self,lo,hi,Cross] at hj <;> linarith
  simp [d,profile,hn lo (.inl rfl),hn hi (.inr rfl)]

open scoped Classical in
theorem D_profile (i : Axis m) (hc : Good c) :
    D (profile i) c = if Prefix (i.val+1) c then 1 else 0 := by
  unfold D
  rw [Finset.sum_eq_single i (fun j _ h => profile_off h.symm c) (by simp)]
  have e : Prefix (i.val+1) c ↔ Prefix i.val c ∧ Cross (c i) := by
    refine ⟨fun h => ⟨fun j hj => h j (by omega),h i (by omega)⟩,?_⟩
    intro h j hj
    rcases Nat.lt_succ_iff.mp hj |>.eq_or_lt with he|hl
    · rw [Fin.ext he]; exact h.2
    · exact h.1 j hl
  simp only [d,profile,pref_tr (i:=i) le_rfl,tr_self,lo,hi,e,Cross]
  have hf := (hc.1 i).2.1
  rcases hc.2 i with ha|ha|ha <;> split_ifs <;> grind

theorem D_match {f u : Co m} {k : ℕ} (ha : (active c).card ≤ k+1)
    (he : ∀ j g, Face g → (active (tr j g c)).card ≤ k → f (tr j g c) = u (tr j g c)) :
    D f c = D u c := by
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : j ∈ active c
  · have hs (g : Seg → Seg) (hg : Face g) : (active (tr j g c)).card ≤ k := by
      rw [active_face _ _ hg,Finset.card_erase_of_mem hj]; omega
    rw [d,d,he j lo (.inl rfl) (hs lo (.inl rfl)),he j hi (.inr rfl) (hs hi (.inr rfl))]
  · simp only [active_iff,ne_eq,not_not] at hj
    simp [d,tr,lo,hi,hj,CharTwo.add_self_eq_zero]

end
end MF31.Cube
