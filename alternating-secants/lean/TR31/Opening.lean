module
public import TR31.OpeningSides
public import TR31.NodeDual

/-! A checked first cut, with excess columns dropped in either child. -/

@[expose] public section
namespace TR31.Opening
open Node (full)
open Binary (support)

theorem sound {p N s A B C : ℕ} {L R : Node} (h : accept p N s A B C L R)
    (_hl : L.Valid) (hr : R.Valid) (hL : L.Independent) (hR : R.Independent) :
    min (N.choose p) (s*(p*(N-p)+1)) ≤ secRank p N s := by
  simp only [accept,Layered.fast_eq,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨hp,hn,hs,ha,hb,hl',hr',ht⟩,okL⟩,okR⟩ := h
  apply ht.trans
  obtain ⟨p,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show p ≠ 0 by omega)
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show N ≠ 0 by omega)
  simp only [Nat.succ_eq_add_one,Nat.add_sub_cancel,Nat.add_sub_add_right] at ha hb hl' hr' okL okR
  have : NeZero n := ⟨by omega⟩
  obtain ⟨u,v,hU,hV⟩ := pair (p:=p) (n:=n) (by omega) (by omega)
  have hu : (support n (full (p+1))).card = p+1 := Node.center_card (by omega)
  have hv : (support n (full n ^^^ full (n-p))).card = p := by
    rw [show full n=2^n-1 by rfl,Binary.complement_support,Finset.card_compl,
      Fintype.card_fin,Node.center_card (by omega)]
    omega
  obtain ⟨f,hf,hx⟩ := supported hu
  obtain ⟨g,hg,hy⟩ := supported hv
  apply join (axes n ∘ f) (axes n ∘ g) u v _ _ hs
  · exact left_good hf hx hy hU hL ha hl' (by omega) okL
  · exact right_good hg hy hx (fun l hh => Submodule.map_le_iff_le_comap.mp (hV l hh))
      (Node.lower.dual hR hr) hb hr' (by omega) (by omega) okR

#print axioms sound
end TR31.Opening
