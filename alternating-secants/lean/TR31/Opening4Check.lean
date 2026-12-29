module
public import TR31.FourBlockCheck

/-! # Bounded arithmetic for the quartic sweeps

Each integer holds three 16-bit fields (the last one can be longer). Integer
division and remainders are used only to recover cut counts. Every inequality
is checked after decoding. The first cubic residual may lose some freely
moving lines at a filling endpoint.
-/
@[expose] public section
namespace TR31.Opening4
open FourBlock

def read (x : ℕ) : Cut := (x%65536, x/65536%65536, x/4294967296)

def lw (s : State) :=
  (4*(s.n-4)+1)*s.A + (s.n-4+1)*s.B + s.f + (14+(s.n-6)*8)*s.h

def rwgt (n y w e z t h : ℕ) :=
  (3*(n-3)+1)*y+(n-3+1)*w+4*e+z+8*h+(1+(n-3)*2)*t

def rightOK (n y w e z t h : ℕ) : Bool :=
  let M := Layered.fast n 3
  let b := n-3
  decide (12 ≤ n ∧ 0 < t ∧ 0 < h ∧ 0 < y ∧ 0 < e ∧
    rwgt n y w e z t h ≤ M ∧ (y+w+t)*(3*b+1) ≤ M ∧ 9*b ≤ z ∧ 21*b ≤ z+4*e)

def counts (s : State) (c : Cut) (drop : ℕ) :=
  rwgt (s.n-1) c.1 (c.2.1-2*c.2.2) (s.A-c.1) (s.B-c.2.1-drop) c.2.2 s.h

def initial (s : State) (c : Cut) (drop : ℕ) : Bool :=
  decide (13 ≤ s.n ∧ c.1 ≤ s.A ∧ c.2.1 ≤ s.B ∧ 2*c.2.2 ≤ c.2.1) &&
    rightOK (s.n-1) c.1 (c.2.1-2*c.2.2) (s.A-c.1) (s.B-c.2.1-drop) c.2.2 s.h

def ok (s : State) (c : Cut) : Bool :=
  initial s c 0 && decide (lw s ≤ Layered.fast s.n 4 ∧
    lw (next s c) + counts s c 0 + s.f = lw s)

def sweep : State → List ℕ → Bool
  | s, [] => decide (12 ≤ s.n) && threshold 4 s.n (ls s)
  | s, j :: js => ok s (read j) && sweep (next s (read j)) js

lemma lw_eq (s : State) : lw s = weight (ls s) := by
  by_cases h : s.h = 0 <;> simp [weight,ls,item,h,lw,add_assoc]

lemma rwgt_eq (n y w e z t h : ℕ) : rwgt n y w e z t h = weight (rs n y w e z t h) := by
  by_cases hh : h = 0 <;> by_cases ht : t = 0 <;>
    simp [weight,rs,item,hh,ht,rwgt,add_assoc]

lemma check_right {n y w e z t h : ℕ} (hc : rightOK n y w e z t h) :
    rCheck n y w e z t h := by
  simp only [rightOK,decide_eq_true_eq] at hc
  obtain ⟨hn,ht,hh,hy,he,hM,hp,hz,hg⟩ := hc
  rw [rCheck,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq]
  refine ⟨hn,Or.inl ?_⟩
  rw [ite_eq_right (by omega : h≠0)]
  let b := n-3
  have hb : 9 ≤ b := by omega
  change rwgt n y w e z t h ≤ _ at hM
  simp only [rwgt] at hM
  change (3*b+1)*y+(b+1)*w+4*e+z+8*h+(1+b*2)*t ≤ _ at hM
  change (y+w+t)*(3*b+1) ≤ _ at hp
  change 9*b ≤ z at hz
  change 21*b ≤ z+4*e at hg
  have h₁ : 1 < b+1 := by omega
  have h₂ : 8 < b+1 := by omega
  have h₃ : b+1 < 1+b*2 := by omega
  have h₄ : 1+b*2 < 3*b+1 := by omega
  have hz' : 0 < z := by omega
  have mx : max (3*b+1) (max (if w=0 then 0 else b+1)
      (max 4 (max 1 (max 8 (max (1+b*2) 0))))) = 3*b+1 := by split <;> omega
  simp only [promote,rs,item,ite_eq_right (ne_of_gt hh),ite_eq_right (ne_of_gt ht),
    ite_eq_right (ne_of_gt hy),ite_eq_right (ne_of_gt he),ite_eq_right (ne_of_gt hz'),
    List.map_cons,List.map_nil,List.cons_append,List.nil_append,List.foldr_cons,List.foldr_nil,
    List.sum_cons,List.sum_nil,List.all_cons,List.all_nil,Bool.and_eq_true,decide_eq_true_eq,
    show n-3=b from rfl,mx]
  simp only [ite_eq_left (show 8<3*b+1 by omega),ite_eq_left h₂,ite_eq_left (show 8<1+b*2 by omega),
    ite_eq_left (show 1≤3*b+1 by omega),ite_eq_left (show 1≤b+1 by omega),
    ite_eq_left (show 1≤1+b*2 by omega),ite_eq_left (show 4≤3*b+1 by omega),
    ite_eq_left (show 4≤b+1 by omega),ite_eq_left (show 4≤1+b*2 by omega),
    ite_eq_left (show 8≤3*b+1 by omega),ite_eq_left (show 8≤b+1 by omega),
    ite_eq_left (show 8≤1+b*2 by omega),ite_eq_right (show ¬8<8 by omega),
    ite_eq_right (show ¬8<4 by omega),ite_eq_right (show ¬8<1 by omega),
    ite_eq_right (show ¬4≤1 by omega),ite_eq_right (show ¬8≤1 by omega),
    ite_eq_right (show ¬8≤4 by omega),ite_eq_left (show 4≤8 by omega),
    ite_eq_left (show 8≤8 by omega),ite_eq_left (show 4≤4 by omega),
    ite_eq_left (show 1≤8 by omega),ite_eq_left (show 1≤4 by omega),
    ite_eq_left (show 1≤1 by omega),Nat.zero_mul,Nat.one_mul,Nat.add_zero,Nat.zero_add]
  exact ⟨by simpa only [Nat.add_assoc] using hp,
    Or.inr (Or.inl (by omega)),Or.inr (Or.inl (by omega)),
    Or.inr (Or.inr (Or.inr (by omega))),Or.inr (Or.inr (Or.inr (by omega))),
    Or.inr (Or.inr (Or.inr (by omega))),Or.inr (Or.inl (by omega)),trivial⟩

lemma ok_step {s : State} {c : Cut} (hc : ok s c) : stepCheck s c := by
  simp only [ok,initial,Bool.and_eq_true,decide_eq_true_eq,lw_eq,counts,rwgt_eq,Nat.sub_zero] at hc
  obtain ⟨⟨⟨hn,hi,hj,hx⟩,hr⟩,hw,he⟩ := hc
  rw [stepCheck,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨⟨hn,hi,hj,hx,hw,he⟩,check_right hr⟩

theorem sweep_ok {s : State} {js : List ℕ} (hc : sweep s js) :
    runCheck s (js.map read) ∧ 12 ≤ (tail s (js.map read)).n ∧
      threshold 4 (tail s (js.map read)).n (ls (tail s (js.map read))) := by
  induction js generalizing s with
  | nil =>
    rw [sweep,Bool.and_eq_true,decide_eq_true_eq] at hc
    exact ⟨rfl,hc⟩
  | cons j js ih =>
    rw [sweep,Bool.and_eq_true] at hc
    have ht := ih hc.2
    rw [List.map_cons,runCheck,Bool.and_eq_true]
    exact ⟨⟨ok_step hc.1,ht.1⟩,ht.2⟩

#print axioms sweep_ok
end TR31.Opening4
