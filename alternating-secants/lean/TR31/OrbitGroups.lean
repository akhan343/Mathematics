module
public import TR31.OrbitEnough
public import TR31.LargePlan

/-! # Grouping labels at the second hyperplane cut -/
@[expose] public section
noncomputable section
namespace TR31.Orbit
open Module Large
variable {p n d a b A B h u v x y z w t : ℕ}

abbrev Groups (x y z w t h : ℕ) := Fin x ⊕ Fin y ⊕ Fin z ⊕ Fin w ⊕ Fin t ⊕ Fin h

def six {α : Type} (x y z w t h : ℕ) (X Y Z W T H : α) : Groups x y z w t h → α :=
  Sum.elim (fun _ => X) (Sum.elim (fun _ => Y) (Sum.elim (fun _ => Z)
    (Sum.elim (fun _ => W) (Sum.elim (fun _ => T) (fun _ => H)))))

lemma six_total (X Y Z W T H : ℕ) :
    (∑ i, six x y z w t h X Y Z W T H i) = x*X+y*Y+z*Z+w*W+t*T+h*H := by
  simp [six,Groups,Fintype.sum_sum_type,Nat.add_assoc]

lemma move_sup (g : Auto n) (S T : Space p n) :
    move g (S ⊔ T) = move g S ⊔ move g T := Submodule.map_sup _ _ _

/-- Ungroup the two stars carried by each label in the fifth group. -/
theorem ungroup {U S H : Space p n} {r : ℕ}
    (ha : x+y = A) (hb : z+w+2*t = B)
    (gx gy gz gw gt gt' gh : Auto n)
    (hs : Good (six x y z w t h (move gx U) (move gy U) (move gz S)
      (move gw S) (move gt S ⊔ move gt' S) (move gh H)) r) :
    Good (three A B h U S H) r := by
  obtain ⟨g,hg⟩ := hs
  let i : (Fin x ⊕ Fin y) ≃ Fin A := Fintype.equivOfCardEq (by simp [ha])
  let j : (Fin z ⊕ Fin w ⊕ Fin t ⊕ Fin t) ≃ Fin B :=
    Fintype.equivOfCardEq (by simp; omega)
  let f : Fin x ⊕ Fin y → Auto n := Sum.elim
    (fun k => gx.trans (g (.inl k)))
    (fun k => gy.trans (g (.inr (.inl k))))
  let e : Fin z ⊕ Fin w ⊕ Fin t ⊕ Fin t → Auto n := Sum.elim
    (fun k => gz.trans (g (.inr (.inr (.inl k))))) (Sum.elim
    (fun k => gw.trans (g (.inr (.inr (.inr (.inl k)))))) (Sum.elim
    (fun k => gt.trans (g (.inr (.inr (.inr (.inr (.inl k)))))))
    (fun k => gt'.trans (g (.inr (.inr (.inr (.inr (.inl k)))))))))
  let l : Fin h → Auto n := fun k => gh.trans (g (.inr (.inr (.inr (.inr (.inr k))))))
  let G := Sum.elim (f ∘ i.symm) (Sum.elim (e ∘ j.symm) l)
  let R := Span (three A B h U S H) G
  have hU (k : Fin x ⊕ Fin y) : move (f k) U ≤ R := by
    apply le_iSup_of_le (.inl (i k))
    simp [three,G]
  have hS (k : Fin z ⊕ Fin w ⊕ Fin t ⊕ Fin t) : move (e k) S ≤ R := by
    apply le_iSup_of_le (.inr (.inl (j k)))
    simp [three,G]
  have hH (k : Fin h) : move (l k) H ≤ R := le_iSup_of_le (.inr (.inr k)) le_rfl
  refine ⟨G,hg.trans (Submodule.finrank_mono (iSup_le ?_))⟩
  rintro (k|k|k|k|k|k) <;> simp only [six,Sum.elim_inl,Sum.elim_inr,move_sup,move_trans]
  · exact hU (.inl k)
  · exact hU (.inr k)
  · exact hS (.inl k)
  · exact hS (.inr (.inl k))
  · exact sup_le (hS (.inr (.inr (.inl k)))) (hS (.inr (.inr (.inr k))))
  · exact hH k

/-- The two dimension lists in the order x, y, z, w, t, h. -/
def ldim (a b u : ℕ) (x y z w t h : ℕ) :=
  six x y z w t h (a*(b-1)+1) b b 0 1 u
def rdim (a b v : ℕ) (x y z w t h : ℕ) :=
  six x y z w t h a ((a-1)*b+1) 1 (b+1) (2*b+1) v

lemma lgood (plan : Second d a b A B h u v) (ha : 1 ≤ a) (hb : 1 ≤ b)
    {X : Groups plan.x plan.y plan.z plan.w plan.t h → Space p n}
    (hX : ∀ i, finrank ℂ (X i) = ldim a b u plan.x plan.y plan.z plan.w plan.t h i)
    (hn : n.choose p = (a+b-1).choose a) :
    Good X (min ((a+b-1).choose a) (left a b plan.x plan.y plan.z h u + plan.t)) := by
  let c := six plan.x plan.y plan.z plan.w plan.t h (a*(b-1)+1) b b 0 0 u
  have hc : ∑ i, c i = left a b plan.x plan.y plan.z h u := by
    unfold c
    rw [six_total]
    unfold left
    ring
  have hw : ∑ i, finrank ℂ (X i) = left a b plan.x plan.y plan.z h u + plan.t := by
    simp only [hX,ldim,six_total]
    unfold left
    ring
  rw [← hn,← hw]
  apply enough X c (D:=3*d)
  · rintro (i|i|i|i|i|i) <;> simp [hX,ldim,c,six]
  · have hm := plan.bound
    have hu := plan.group
    have hb' := Nat.mul_le_mul_right b ha
    have hd := Nat.mul_le_mul_left a (Nat.sub_le b 1)
    rintro (i|i|i|i|i|i) <;> simp [hX,ldim,six] <;> omega
  · rw [hc,hn]; exact plan.room₀

lemma rgood (plan : Second d a b A B h u v) (ha : 1 ≤ a) (hb : 1 ≤ b)
    {Y : Groups plan.x plan.y plan.z plan.w plan.t h → Space p n}
    (hY : ∀ i, finrank ℂ (Y i) = rdim a b v plan.x plan.y plan.z plan.w plan.t h i)
    (hn : n.choose p = (a+b-1).choose (a-1)) :
    Good Y (min ((a+b-1).choose (a-1)) (right a b plan.x plan.y plan.w plan.t h v + plan.z)) := by
  let c := six plan.x plan.y plan.z plan.w plan.t h a ((a-1)*b+1) 0 (b+1) (2*b+1) v
  have hc : ∑ i, c i = right a b plan.x plan.y plan.w plan.t h v := by
    unfold c
    rw [six_total]
    unfold right
    ring
  have hw : ∑ i, finrank ℂ (Y i) = right a b plan.x plan.y plan.w plan.t h v + plan.z := by
    simp only [hY,rdim,six_total]
    unfold right
    ring
  rw [← hn,← hw]
  apply enough Y c (D:=3*d)
  · rintro (i|i|i|i|i|i) <;> simp [hY,rdim,c,six]
  · have hm := plan.bound
    have hv := plan.group
    have ha' := Nat.mul_le_mul_left a hb
    have hb' := Nat.mul_le_mul_right b ha
    have hd := Nat.mul_le_mul_right b (Nat.sub_le a 1)
    rintro (i|i|i|i|i|i) <;> simp [hY,rdim,six] <;> omega
  · rw [hc,hn]
    exact plan.room₁

end TR31.Orbit
