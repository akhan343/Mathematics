module

public import MF31.Profile

@[expose] public section
namespace MF31.Cube
noncomputable section
open Function
open CharTwo
variable {m : ℕ}

variable {c : Cell m} {F : Point m → Point m} {i j : Axis m}

theorem side_sign (h : Witness F) (hc : Good c) (hz : Wall Z c)
    (hp : Prefix i.val c) (ha : (active c).card ≤ i.val) :
    sign i (F (ctr c)) = if 0 < (c i).1 then 1 else 0 := by
  have he := hp.fixed ha
  have hv : F (ctr c) i = (c i).1 := by
    rw [h.side _ (ctr_mem hc.1) hz.ctr_eq,show ctr c i = (c i).1 by simp only [ctr,mid]; linarith]
    split
    · rfl
    next hn =>
      have h0 (j : Axis m) (hj : j.val < m) : ctr c j = 0 := by
        have hh := hp j (by omega)
        unfold Cross at hh
        simp only [ctr,mid]
        rcases hc.2 j with h'|h'|h' <;> linarith
      rw [height_eq_one _ h0,one_mul]
  rw [sign,hv]
  rcases hc.2 i with h'|h'|h' <;> split_ifs <;> grind

theorem idx_val {k : ℕ} (hk : k < m+2) : (idx m k).val = k := Nat.mod_eq_of_lt hk

theorem co_side (h : Witness F) (hc : Good c) (hz : Wall Z c) (k : ℕ) (hk : k < m+2)
    (ha : (active c).card ≤ k) : co F k c = profile (idx m k) c := by
  classical
  induction k generalizing c with
  | zero =>
    have hp : Prefix (0 : Axis m).val c := by simp [Prefix]
    change sign 0 (F (ctr c)) = profile 0 c
    rw [side_sign h hc hz hp ha,profile,if_congr (and_iff_right hp) rfl rfl]
  | succ k ih =>
    have eq := D_match (c:=c) (f:=co F k) (u:=profile (idx m k)) ha
      (fun j g hg hdim => ih (hc.cut (.inl hg) j) (hz.cut hc.1 (.inl hg) j) (by omega) hdim)
    change sign (idx m (k+1)) (F (ctr c)) * D (co F k) c = _
    rw [eq,D_profile _ hc,idx_val (show k < m+2 by omega),profile,idx_val hk]
    by_cases hp : Prefix (k+1) c
    · have he : Prefix (idx m (k+1)).val c := by rwa [idx_val hk]
      rw [side_sign h hc hz he (by rwa [idx_val hk])]
      simp [hp]
    · simp [hp]

theorem R_profile (i j : Axis m) (hc : Good c) (ha : (active c).card ≤ i.val) :
    R j (profile i) c = profile i c := by
  classical
  by_cases hp : Prefix i.val c
  · rcases lt_trichotomy j i with hl|rfl|hl
    · have ht := hp j hl
      unfold Cross at ht
      have he : (c j).1 = -(c j).2 := by
        rcases hc.2 j with h'|h'|h' <;> linarith
      have midp : Prefix i.val (tr j inner c) := by
        intro a h
        by_cases hj : a = j
        · subst a; simp only [tr_self,inner,Cross]; constructor <;> linarith
        rw [tr_other hj]
        exact hp a h
      have hL : ¬Prefix i.val (tr j left c) := by
        intro h; have t := h j hl; simp only [tr_self,left,Cross] at t; linarith
      have hR : ¬Prefix i.val (tr j right c) := by
        intro h; have t := h j hl; simp only [tr_self,right,Cross] at t; linarith
      simp [R,profile,hL,hR,midp,hp,ne_of_gt hl]
    · have e := hp.fixed ha
      simp [R,profile,pref_tr (i:=j) le_rfl,hp,left,right,inner,e,
        show (2*(c j).2+(c j).2)/3 = (c j).2 by ring,
        show ((c j).2+2*(c j).2)/3 = (c j).2 by ring,CharTwo.add_self_eq_zero]
    · simp [R,profile,pref_tr (i:=i) (j:=j) (le_of_lt hl),ne_of_lt hl,CharTwo.add_self_eq_zero]
  · have e (g : Seg → Seg) (hg : Third g) : ¬Prefix i.val (tr j g c) := by
      intro p
      apply hp
      intro a h
      obtain ⟨l,_,u⟩ := part_tr hc.1 (.inr hg) j a
      exact ⟨l.trans_lt (p a h).1,(p a h).2.trans_le u⟩
    simp [R,profile,hp,e left (.inl rfl),e inner (.inr (.inl rfl)),e right (.inr (.inr rfl))]

theorem mesh_side (h : Witness F) (n k : ℕ) (hk : k < m+2)
    (hc : Good c) (hz : Wall Z c) (ha : (active c).card ≤ k) :
    mesh n (co F k) c = profile (idx m k) c := by
  induction n generalizing c with
  | zero => exact co_side h hc hz k hk ha
  | succ n ih =>
    have step (l : List (Axis m)) (u : Cell m) (hu : Good u) (hw : Wall Z u)
        (hd : (active u).card ≤ k) :
        refineAll l (mesh n (co F k)) u = profile (idx m k) u := by
      induction l generalizing u with
      | nil => exact ih hu hw hd
      | cons j l hl =>
        have e (g : Seg → Seg) (hg : Third g) :
            refineAll l (mesh n (co F k)) (tr j g u) = profile (idx m k) (tr j g u) :=
          hl _ (hu.cut (.inr hg) j) (hw.cut hu.1 (.inr hg) j)
            ((Finset.card_le_card (active_cut hu.1 j (.inr hg))).trans hd)
        change R j (refineAll l (mesh n (co F k))) u = _
        rw [R,e left (.inl rfl),e inner (.inr (.inl rfl)),e right (.inr (.inr rfl))]
        exact R_profile _ _ hu (by rwa [idx_val hk])
    exact step _ c hc hz ha

end
end MF31.Cube
