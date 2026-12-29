module
public import TR31.Bridge4Check

/-! # Arithmetic endpoint tests with a second cut for cubic residuals -/
@[expose] public section
namespace TR31.Bridge4
open FourBlock Forest
open Opening4 (vNode vChild wChild vSizes wSizes vSizes_eq vValid vSplit v_enlarge
  vertical copair_length vw v_allow read lw counts combine)

def verticalOK (n A B h l y z : ℕ) : Bool :=
  decide (16 ≤ n ∧ 0<h ∧ l ≤ A ∧ 2*y ≤ A-l ∧ z ≤ l) &&
    promote 3 (n-1) 12 (vSizes (n-1) A B h l y z) &&
    threshold 2 (n-1) (wSizes (n-1) B l y)

def test (n s A B h l y z d j : ℕ) (js : List ℕ) : Bool :=
  let a : State := ⟨n,A,B,0,h⟩
  let c := read j
  decide (A+B+2*h=s ∧ min (Layered.fast (n+1) 4) (s*(4*(n+1-4)+1)) ≤
    lw (next a c)+counts a c d+vw n A B h l y z) &&
    initial a c d && sweep (next a c) js && verticalOK n A B h l y z

theorem right_lower_bound (inp : Quartic.Inputs) {n A B h l y z : ℕ}
    (hc : verticalOK n A B h l y z) : (vNode n A B h).lower (vw n A B h l y z) := by
  simp only [verticalOK,Bool.and_eq_true,decide_eq_true_eq] at hc
  obtain ⟨⟨⟨hn,hh,hl,hy,hz⟩,ha⟩,hb⟩ := hc
  obtain _|n := n
  · omega
  rw [Nat.add_sub_cancel,← vSizes_eq (by omega)] at ha
  have ha' : (vChild n A B h l y z).Independent := by
    apply arithmetic_promote (fun j => inp.cubic n j (by omega)) (vValid (by omega)) _ ha
    intro g hg
    have hm : g = (vertical,h) ∨ g=(Node.copair 3 n,y) := by
      by_cases hy' : y=0 <;> simp [vChild,Node.addRun,hy'] at hg <;> tauto
    rcases hm with rfl|rfl
    · exact Or.inr (Or.inl (le_refl 12))
    · exact Or.inr (Or.inl ((copair_length (show 3 ≤ n by omega)).le.trans (by decide)))
  have hB : (wChild n B l y).Valid :=
    ⟨show 0<2 by decide,show 2<n by omega,by simp [wChild]⟩
  have hb' := arithmetic_prefix hB hb
  have he := (vSplit (n:=n) (B:=B) (by omega) hh hl hy).good
    ((Node.lower_iff _ _).mp (v_enlarge hz ha')) ((Node.lower_iff _ _).mp hb')
  rw [Node.lower_iff,vw,Nat.add_sub_cancel,← vSizes_eq (by omega)]
  exact he

theorem prove (inp : Quartic.Inputs) {n s A B h l y z d j : ℕ} {js : List ℕ}
    (hc : test n s A B h l y z d j js) : Goal 4 (n+1) s := by
  simp only [test,Bool.and_eq_true,decide_eq_true_eq,Layered.fast_eq] at hc
  obtain ⟨⟨⟨⟨hs,ht⟩,hi⟩,hp⟩,hv⟩ := hc
  have hr := right_lower_bound inp hv
  have hl := left_lower inp (by rfl) hi hp
  simp only [initial,Bool.and_eq_true,decide_eq_true_eq] at hi
  have hn : 13 ≤ n := hi.1.1
  exact ht.trans (combine (u:=vNode n A B h) (by omega) hs hl rfl rfl (v_allow n A B h) hr)

#print axioms right_lower_bound
#print axioms prove
end TR31.Bridge4
