module
public import TR31.OrbitGroups
public import TR31.OrbitCut

/-! # Both orientations of the second cut in the large-format argument -/
@[expose] public section
noncomputable section
namespace TR31.Orbit
open Module Large
variable {p n d b A B h u v : ℕ}

lemma Pure.forward {M : Space (p+1) (n+1)} {u v : ℕ} (h : Pure M u v) :
    Forward M u v := by
  obtain ⟨X,Y,hX,hY,hu,hv⟩ := h
  exact ⟨X,Y,Transfer.projected_of_inside hX,hY,hu,hv⟩

theorem second {U S H : Space (p+1) (n+1)}
    (hn : n = p+b) (hp : 4 ≤ p) (hb : 5 ≤ b)
    (plan : Second d (p+1) b A B h u v)
    (std : Standard b U S) (grp : ∃ g, Pure (move g H) u v) :
    Good (three A B h U S H) (min ((p+1+b).choose (p+1)) (wt (p+1) b A B h (u+v))) := by
  obtain ⟨⟨gx,hx⟩,⟨gy,hy⟩,⟨gz,hz⟩,⟨gw,hw⟩,⟨gt,gt',ht⟩⟩ := std
  obtain ⟨gh,hh⟩ := grp
  let M := six plan.x plan.y plan.z plan.w plan.t h (move gx U) (move gy U)
    (move gz S) (move gw S) (move gt S ⊔ move gt' S) (move gh H)
  have hs : ∀ i, Reverse (M i)
      (ldim (p+1) b u plan.x plan.y plan.z plan.w plan.t h i)
      (rdim (p+1) b v plan.x plan.y plan.z plan.w plan.t h i) := by
    rintro (i|i|i|i|i|i)
    · exact hx.reverse
    · exact hy.reverse
    · exact hz.reverse
    · exact hw.reverse
    · exact ht
    · exact hh.reverse
  unfold Reverse at hs
  choose X Y hX hY hXi hYi using hs
  have hA := lgood plan (by omega) (by omega) hXi (by rw [show p+1+b-1=n by omega])
  have hB := rgood plan (by omega) (by omega) hYi (by rw [show p+1+b-1=n by omega]; rfl)
  apply ungroup plan.ordinary plan.stars gx gy gz gw gt gt' gh
  exact (reverse_cut hX hY hA hB).mono plan.total

theorem co_second {U S H : Space (p+1) (n+1)}
    (hn : n = p+b) (hp : 3 ≤ p) (hb : 5 ≤ b)
    (plan : Second d b (p+1) A B h u v)
    (std : CoStandard b U S) (grp : ∃ g, Pure (move g H) v u) :
    Good (three A B h U S H) (min ((b+(p+1)).choose b) (wt b (p+1) A B h (u+v))) := by
  obtain ⟨⟨gx,hx⟩,⟨gy,hy⟩,⟨gz,hz⟩,⟨gw,hw⟩,⟨gt,gt',ht⟩⟩ := std
  obtain ⟨gh,hh⟩ := grp
  let M := six plan.x plan.y plan.z plan.w plan.t h (move gx U) (move gy U)
    (move gz S) (move gw S) (move gt S ⊔ move gt' S) (move gh H)
  have hs : ∀ i, Forward (M i)
      (rdim b (p+1) v plan.x plan.y plan.z plan.w plan.t h i)
      (ldim b (p+1) u plan.x plan.y plan.z plan.w plan.t h i) := by
    rintro (i|i|i|i|i|i)
    · exact hx.forward
    · exact hy.forward
    · exact hz.forward
    · exact hw.forward
    · exact ht
    · exact hh.forward
  unfold Forward at hs
  choose X Y hX hY hXi hYi using hs
  have hA := rgood plan (by omega) (by omega) hXi (by
    rw [show b+(p+1)-1=n by omega]; exact Nat.choose_symm_of_eq_add (by omega))
  have hB := lgood plan (by omega) (by omega) hYi (by
    rw [show b+(p+1)-1=n by omega]; exact Nat.choose_symm_of_eq_add hn)
  apply ungroup plan.ordinary plan.stars gx gy gz gw gt gt' gh
  apply (cut hX hY hA hB).mono
  exact plan.total.trans_eq (Nat.add_comm _ _)

#print axioms second
#print axioms co_second
end TR31.Orbit
