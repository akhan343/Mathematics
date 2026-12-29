module
public import TR31.OrbitNested
public import TR31.OrbitLayers

/-! # The face-space side of the repeated-cut argument -/
@[expose] public section
noncomputable section
namespace TR31.Orbit
open Module Large
variable {p q n A B h : ℕ}

lemma co_small (hp : 4 ≤ p) (plan : CoPlan p q A B h)
    {Y : Groups 0 A plan.z plan.w plan.t h → Space (p-2) n}
    (hY : ∀ i, finrank ℂ (Y i) = ldim q (p-1) 0 0 A plan.z plan.w plan.t h i)
    (hn : n.choose (p-2) = (q+(p-1)-1).choose q) :
    Good Y (min ((q+(p-1)-1).choose q) ((plan.z+A)*(p-1)+plan.t)) := by
  let c := six 0 A plan.z plan.w plan.t h 0 (p-1) (p-1) 0 0 0
  have hc : ∑ i, c i = (plan.z+A)*(p-1) := by
    unfold c
    rw [six_total]
    ring
  have hw : ∑ i, finrank ℂ (Y i) = (plan.z+A)*(p-1)+plan.t := by
    simp only [hY,ldim,six_total]
    ring
  rw [← hn,← hw]
  apply layers Y c c (D:=p-1) (m:=1)
  · rintro (i|i|i|i|i|i)
    · exact Fin.elim0 i
    all_goals simp [hY,ldim,six]
    omega
  · rintro (i|i|i|i|i|i)
    · exact Fin.elim0 i
    all_goals simp [hY,ldim,c,six]
  · rintro (i|i|i|i|i|i)
    · exact Fin.elim0 i
    all_goals simp [hY,ldim,c,six]
  · rw [hc,hn,show p-1-1=p-2 by omega]
    exact plan.leftRoom
  · rw [hc,hn]
    have := plan.leftRoom
    omega

lemma co_large (hp : 4 ≤ p) (hq : 6 ≤ q) (plan : CoPlan p q A B h)
    {X : Groups 0 A plan.z plan.w plan.t h → Space (p-1) n}
    (hX : ∀ i, finrank ℂ (X i) = rdim q (p-1) (3*p+1) 0 A plan.z plan.w plan.t h i)
    (hn : n.choose (p-1) = (q+(p-1)-1).choose (q-1)) :
    Good X (min ((q+(p-1)-1).choose (q-1))
      (right q (p-1) 0 A plan.w plan.t h (3*p+1)+plan.z)) := by
  let b := six 0 A plan.z plan.w plan.t h 0 ((q-1)*(p-1)+1) 0 0 0 0
  let c := six 0 A plan.z plan.w plan.t h 0 ((q-1)*(p-1)+1) 0 (p-1+1) (2*(p-1)+1) (3*p+1)
  have hb : ∑ i, b i = A*((q-1)*(p-1)+1) := by
    unfold b
    rw [six_total]
    ring
  have hc : ∑ i, c i = right q (p-1) 0 A plan.w plan.t h (3*p+1) := by
    unfold c
    rw [six_total]
    unfold right
    ring
  have hw : ∑ i, finrank ℂ (X i) = right q (p-1) 0 A plan.w plan.t h (3*p+1)+plan.z := by
    simp only [hX,rdim,six_total]
    unfold right
    ring
  rw [← hn,← hw]
  apply layers X b c (D:=(q-1)*(p-1)+1) (m:=3*p+1)
  · have hz := Nat.mul_le_mul_right (p-1) (show 5 ≤ q-1 by omega)
    rintro (i|i|i|i|i|i)
    · exact Fin.elim0 i
    all_goals simp [hX,rdim,six]
    all_goals omega
  · rintro (i|i|i|i|i|i)
    · exact Fin.elim0 i
    all_goals simp [hX,rdim,b,six]
    all_goals omega
  · rintro (i|i|i|i|i|i)
    · exact Fin.elim0 i
    all_goals simp [hX,rdim,c,six]
  · rw [hb,hn,Nat.add_sub_cancel]
    exact plan.large
  · rw [hc,hn,Nat.add_sub_cancel,Nat.add_sub_cancel]
    exact plan.small

theorem co_chain {k : ℕ} {U S H : Space (k+1) (n+1)}
    (hn : n = k+q) (hk : 2 ≤ k) (hq : 6 ≤ q)
    (plan : CoPlan (k+2) q A B h)
    (std : CoStandard q U S) (grp : ∃ g, Pure (move g H) (3*(k+2)+1) 0) :
    Good (three A B h U S H)
      (min ((q+(k+2-1)).choose q) (wt q (k+2-1) A B h (3*(k+2)+1))) := by
  obtain ⟨⟨gx,hx⟩,⟨gy,hy⟩,⟨gz,hz⟩,⟨gw,hw⟩,⟨gt,gt',ht⟩⟩ := std
  obtain ⟨gh,hh⟩ := grp
  let M := six 0 A plan.z plan.w plan.t h (move gx U) (move gy U)
    (move gz S) (move gw S) (move gt S ⊔ move gt' S) (move gh H)
  have hs : ∀ i, Forward (M i)
      (rdim q (k+2-1) (3*(k+2)+1) 0 A plan.z plan.w plan.t h i)
      (ldim q (k+2-1) 0 0 A plan.z plan.w plan.t h i) := by
    rintro (i|i|i|i|i|i)
    · exact hx.forward
    · exact hy.forward
    · exact hz.forward
    · exact hw.forward
    · exact ht
    · exact hh.forward
  unfold Forward at hs
  choose X Y hX hY hXi hYi using hs
  have hA := co_large (by omega) hq plan (X:=X) hXi (by
    rw [show q+(k+2-1)-1=n by omega]; exact Nat.choose_symm_of_eq_add (by omega))
  have hB := co_small (by omega) plan (Y:=Y) hYi (by
    rw [show q+(k+2-1)-1=n by omega]; exact Nat.choose_symm_of_eq_add hn)
  apply ungroup (Nat.zero_add A) plan.stars gx gy gz gw gt gt' gh
  exact (cut hX hY hA hB).mono (plan.total.trans_eq (Nat.add_comm _ _))

#print axioms co_chain
end TR31.Orbit
