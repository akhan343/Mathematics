module
public import TR31.Opening4Right

/-! # Short opening certificates for the upper quartic range

Both branches keep all their original masks. At a filling endpoint the
excess can be discarded entirely among freely moving lines after the second cut.
-/
@[expose] public section
namespace TR31.Opening4
open FourBlock Forest
open Node (full)
open Binary (support)

def vAllow (n A B h : ℕ) (u : Node) : Bool :=
  Opening.allow u.complement B A h (fun x => Opening.vertical 4 (full n ^^^ x))
    (fun x => Opening.near (full n ^^^ x) (full n ^^^ full (n-3)))

def test (n s A B h l y z d j : ℕ) (js : List ℕ) : Bool :=
  let a : State := ⟨n,A,B,0,h⟩
  let c := read j
  decide (A+B+2*h=s ∧ min (Layered.fast (n+1) 4) (s*(4*(n+1-4)+1)) ≤
    lw (next a c)+counts a c d+vw n A B h l y z) &&
    initial a c d && sweep (next a c) js && verticalOK n A B h l y z

lemma twice (u : Node) (hn : u.a ≤ u.n) : u.complement.complement=u := by
  have hlist : (u.extra.map (fun (g,k) => ((Binary.complement u.n g).reverse,k))).map
      (fun (g,k) => ((Binary.complement u.n g).reverse,k)) = u.extra := by
    simp [Function.comp_def,Binary.complement,List.map_reverse,← Nat.xor_assoc]
  unfold Node.complement
  simp only [Nat.sub_sub_self hn,hlist]

theorem combine {n s A B h r r' : ℕ} {u : Node} (hn : 12 ≤ n)
    (hs : A+B+2*h=s) (hl : (L ⟨n,A,B,0,h⟩).lower r)
    (ha : u.a=3) (hu : u.n=n) (hv : vAllow n A B h u)
    (hr : u.lower r') :
    r+r' ≤ secRank 4 (n+1) s := by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨w,z,hU,hV⟩ := Opening.pair (p:=3) (n:=n) (by decide) (by omega)
  have hx : (support n (full 4)).card = 4 := Node.center_card (by omega)
  have hy : (support n (full n ^^^ full (n-3))).card = 3 := by
    rw [show full n=2^n-1 by rfl,Binary.complement_support,Finset.card_compl,
      Fintype.card_fin,Node.center_card (by omega)]
    omega
  obtain ⟨f,hf,hx⟩ := Opening.supported hx
  obtain ⟨g,hg,hy⟩ := Opening.supported hy
  apply Opening.join (Opening.axes n ∘ f) (Opening.axes n ∘ g) w z _ _ hs
  · exact Opening.left_good hf hx hy hU hl rfl rfl (by omega)
      (FourBlock.allow ⟨n,A,B,0,h⟩ hn rfl)
  · have ht : u.complement.complement.lower r' := by
      rw [twice u (by omega)]
      exact hr
    exact Opening.right_good hg hy hx (fun l hh => Submodule.map_le_iff_le_comap.mp (hV l hh))
      ht (by simp [Node.complement,ha,hu]) hu (by omega) (by decide) hv

theorem prove (inp : Quartic.Inputs) {n s A B h l y z d j : ℕ} {js : List ℕ}
    (hc : test n s A B h l y z d j js) : Goal 4 (n+1) s := by
  simp only [test,Bool.and_eq_true,decide_eq_true_eq,Layered.fast_eq] at hc
  obtain ⟨⟨⟨⟨hs,ht⟩,hi⟩,hp⟩,hv⟩ := hc
  have hr := right_lower_bound hv
  have hl := left_lower inp (by rfl) hi hp
  simp only [initial,Bool.and_eq_true,decide_eq_true_eq] at hi
  have hn : 13 ≤ n := hi.1.1
  exact ht.trans (combine (u:=vNode n A B h) (by omega) hs hl rfl rfl (v_allow n A B h) hr)

#print axioms prove
end TR31.Opening4
