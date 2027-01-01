module
public import MF31.TriGrid
@[expose] public section
namespace MF31.Cube.Ternary
noncomputable section
open Function
variable {m : ℕ}

def axes (m : ℕ) : ℕ → List (Axis m)
  | 0 => []
  | k+1 => idx m k :: axes m k

open scoped Classical in
theorem id_co (k : ℕ) (hk : k ≤ m+2) {c : Cell m} (hc : Good c) (w : Test m) :
    cochain id k c w = if Prefix k c then w (axes m k) else 0 := by
  induction k generalizing w c with
  | zero =>
    have hp : Prefix 0 c := by simp [Prefix]
    rw [ite_eq_left hp]; rfl
  | succ k ih =>
    let i := idx m k
    have hi' : i.val = k := Nat.mod_eq_of_lt (by omega)
    have e (j : Axis m) (b : Seg → Seg) (hb : Face b) :
        (if sign id k (tr j b c) then cochain id k (tr j b c) else 0) (ins j w) =
          if 0 < ctr (tr j b c) i ∧ Prefix k (tr j b c) then w (j::axes m k) else 0 := by
      split
      · next h =>
          rw [if_congr (and_iff_right (show 0 < ctr (tr j b c) i from h)) rfl rfl]
          exact ih (by omega) (hc.cut (.inl hb) j) _
      next h => rw [ite_eq_right fun hh => h hh.1];rfl
    have ep (j : Axis m) (hj : i ≤ j) (b : Seg → Seg) :
        Prefix k (tr j b c) ↔ Prefix k c := by
      rw [←hi']; exact pref_tr hj _ _
    rw [cochain,bd_apply,Finset.sum_eq_single i]
    · have h : Prefix (k+1) c ↔ Prefix k c ∧ Cross (c i) := by
        refine ⟨fun h => ⟨fun a ha => h a (by omega),h i (by omega)⟩,?_⟩
        intro h a ha
        by_cases he : a = i
        · subst a;exact h.2
        exact h.1 a (lt_of_le_of_ne (Nat.le_of_lt_succ ha) (fun ha' => he (Fin.ext (ha'.trans hi'.symm))))
      rw [diff_apply,e _ _ (.inr rfl),e _ _ (.inl rfl),axes]
      change _ = if Prefix (k+1) c then w (i::axes m k) else 0
      simp only [ep i le_rfl,ctr,tr_self,hi,lo,mid,h,Cross]
      have hf := (hc.1 i).2.1
      rcases hc.2 i with h'|h'|h' <;> split_ifs <;> simp
      all_goals grind
    · intro j _ hj
      rw [diff_apply,e _ _ (.inr rfl),e _ _ (.inl rfl)]
      rcases lt_or_gt_of_ne hj with hl|hl
      · have hn (b : Seg → Seg) (hb : Face b) : ¬Prefix k (tr j b c) := by
          intro p
          have ht := p j (lt_of_lt_of_eq (show j.val < i.val from hl) hi')
          rcases hb with rfl|rfl <;> simp only [tr_self,hi,lo,Cross] at ht <;> linarith
        simp only [hn lo (.inl rfl),hn hi (.inr rfl),and_false,↓reduceIte,sub_self]
      simp only [ep j hl.le,ctr,tr_other hj.symm,sub_self]
    simp

theorem axes_all (k : ℕ) (hk : k ≤ m+2) : (axes m k).Nodup ∧
    ∀ i : Axis m, i ∈ axes m k ↔ i.val < k := by
  induction k with
  | zero => simp [axes]
  | succ k ih =>
    have hx : (idx m k).val = k := Nat.mod_eq_of_lt (by omega)
    obtain ⟨hn,h⟩ := ih (by omega)
    simp only [axes,List.nodup_cons,h,hn,and_true,hx,lt_self_iff_false,not_false_eq_true,
      true_and,List.mem_cons]
    intro i
    rw [Fin.ext_iff,hx]
    omega

def degree (n : ℕ) (F : Point m → Point m) := mesh n (cochain F (m+2)) whole

open scoped Classical in
theorem id_mesh (n : ℕ) {c : Cell m} (hc : Good c) (w : Test m) :
    mesh n (cochain id (m+2)) c w = if Prefix (m+2) c then w (axes m (m+2)) else 0 := by
  induction n generalizing c with
  | zero => exact id_co _ le_rfl hc w
  | succ n ih =>
    have step (l : List (Axis m)) (u : Cell m) (hu : Good u) :
        applyCuts l (mesh n (cochain id (m+2))) u w =
        if Prefix (m+2) u then w (axes m (m+2)) else 0 := by
      induction l generalizing u with
      | nil => exact ih hu
      | cons j l hl =>
        rw [show applyCuts (j::l) = cut3 j ∘ applyCuts l from rfl,comp_apply,cut3]
        split
        · exact hl u hu
        simp only [AddMonoidHom.add_apply,hl _ (hu.cut (.inr (.inl rfl)) j),
          hl _ (hu.cut (.inr (.inr (.inl rfl))) j),hl _ (hu.cut (.inr (.inr (.inr rfl))) j)]
        by_cases hp : Prefix (m+2) u
        · have ht := hp j j.isLt
          unfold Cross at ht
          have he : (u j).1 = -(u j).2 := by
            rcases hu.2 j with h'|h'|h' <;> linarith
          have midp : Prefix (m+2) (tr j inner u) := by
            intro a h
            by_cases hj : a = j
            · subst a; simp only [tr_self,inner,Cross]; constructor <;> linarith
            rw [tr_other hj]
            exact hp a h
          have hL : ¬Prefix (m+2) (tr j left u) := by
            intro h; have t := h j j.isLt; simp only [tr_self,left,Cross] at t; linarith
          have hR : ¬Prefix (m+2) (tr j right u) := by
            intro h; have t := h j j.isLt; simp only [tr_self,right,Cross] at t; linarith
          simp [hL,hR,midp,hp]
        have e (g : Seg → Seg) (hg : Third g) : ¬Prefix (m+2) (tr j g u) := by
          intro p
          apply hp
          intro a h
          obtain ⟨l,_,r⟩ := part_tr hu.1 (.inr hg) j a
          exact ⟨l.trans_lt (p a h).1,(p a h).2.trans_le r⟩
        simp [hp,e left (.inl rfl),e inner (.inr (.inl rfl)),e right (.inr (.inr rfl))]
    exact step _ _ hc

theorem degree_id (n : ℕ) (w : Test m) : degree n id w = w (axes m (m+2)) := by
  have hp : Prefix (m+2) (whole (m:=m)) := by simp [Prefix,Cross,whole]
  rw [degree,id_mesh n whole_good,ite_eq_left hp]

end
end MF31.Cube.Ternary
