module
public import TR31.FourBlockStop
public import TR31.NodeSplit

/-! Removing the last coordinate sends the two tangent balls to the
same two balls in one lower dimension and the eight fixed three-faces. -/

@[expose] public section
namespace TR31.FourBlock
variable {n p : ℕ} {s : State} {c : Cut}
open Node (part parts addRun canonical)

lemma erase {x : ℕ} (hx : x < 2^(n+1)) : Node.eraseAxis n x = x % 2^n := by
  rw [Node.eraseAxis,Nat.shiftRight_eq_div_pow,Nat.div_eq_of_lt hx]
  simp

lemma part_low (b : Bool) {g : List ℕ} (hg : ∀ x ∈ g, x < 2^n) :
    part n b g = if b then [] else g := by
  induction g with
  | nil => simp [part]
  | cons x xs ih =>
    have hl := hg x List.mem_cons_self
    have hs := ih (fun _ hx => hg _ (List.mem_cons_of_mem _ hx))
    have he : Node.eraseAxis n x = x := by
      rw [erase (hl.trans (Nat.pow_lt_pow_right (by decide) n.lt_succ_self)),Nat.mod_eq_of_lt hl]
    cases b <;> simp [part,Nat.testBit_lt_two_pow hl,he] at hs ⊢ <;> exact hs

lemma part_high (b : Bool) {g : List ℕ} (hg : ∀ x ∈ g, x < 2^n) :
    part n b (g.map fun x => 2^n+x) = if b then g else [] := by
  induction g with
  | nil => simp [part]
  | cons x xs ih =>
    have hl := hg x List.mem_cons_self
    have hs := ih (fun _ hx => hg _ (List.mem_cons_of_mem _ hx))
    have he : Node.eraseAxis n (2^n+x) = x := by
      rw [erase (fresh_bit hl).1,Nat.add_mod_left,Nat.mod_eq_of_lt hl]
    have hb := Nat.testBit_log2 (show 2^n+x ≠ 0 by positivity)
    rw [(fresh_bit hl).2] at hb
    cases b <;> simp [part,hb,he] at hs ⊢ <;> exact hs

lemma part_X (hn : 6 ≤ n) (b : Bool) :
    part n b (X (n+1)) = if b then Y else X n := by
  rw [X_succ hn,show ∀ a c, part n b (a++c) = part n b a ++ part n b c by
    intros; simp [part]]
  rw [part_low b (fun x hx => ((X_ok hn).2 x hx).1),
    part_high b (fun x hx => ((Y_ok hn).2 x hx).1)]
  cases b <;> simp

lemma canon {g : List ℕ} {k : ℕ} (he : g.length ≠ 0) (h₁ : g.length ≠ 1)
    (h₂ : g.length ≠ n-p+1) (h₃ : g.length ≠ p+1) :
    canonical p n (addRun [] g k) = ⟨0,0,0,addRun [] g k⟩ := by
  by_cases h : k = 0
  · simp [addRun,h,canonical]
  have h' : g ≠ [] := by simpa using he
  simp [addRun,h,canonical,Node.classify,h',h₁,h₂,h₃,Node.merge]

def split (s : State) (c : Cut) : Node.Step :=
  ⟨c.1,c.2.1,0,c.2.2,0,if s.h = 0 then [] else [s.n-1]⟩

def rightChild (s : State) (c : Cut) : Node :=
  R (s.n-1) c.1 (c.2.1-2*c.2.2) (s.A-c.1) (s.B-c.2.1) c.2.2 s.h

lemma split_parts (hn : 13 ≤ s.n) (b : Bool) :
    parts b (split s c).axes (L s).extra =
      addRun [] (if b then Y else X (s.n-1)) s.h := by
  have ht : part (s.n-1) b (X s.n) = if b then Y else X (s.n-1) := by
    have h := part_X (n:=s.n-1) (by omega) b
    rwa [Nat.sub_add_cancel (by omega)] at h
  by_cases hh : s.h = 0 <;> simp [parts,split,L,addRun,hh,ht]

lemma split_left (hn : 13 ≤ s.n) : (L s).left (split s c) = L (next s c) := by
  have ht : canonical 4 (s.n-1) (addRun [] (X (s.n-1)) s.h) =
      ⟨0,0,0,addRun [] (X (s.n-1)) s.h⟩ := by
    apply canon <;> rw [X_length] <;> omega
  rw [Node.left,split_parts hn]
  simp only [Bool.false_eq_true,ite_false,show (L s).a = 4 by rfl,show (L s).n = s.n by rfl,ht]
  simp [split,L,next,addRun]
  rfl

lemma split_right (hn : 13 ≤ s.n) : (L s).right (split s c) = rightChild s c := by
  have ht : canonical 3 (s.n-1) (addRun [] Y s.h) =
      ⟨0,0,0,addRun [] Y s.h⟩ := by
    apply canon <;> rw [show Y.length=8 by rfl] <;> omega
  rw [Node.right,split_parts hn]
  simp only [ite_true,show (L s).a-1 = 3 by rfl,show (L s).n = s.n by rfl,ht]
  simp [split,L,rightChild,R]

theorem verified_split (hc : stepCheck s c = true) : (L s).splitCheck (split s c) = true := by
  rw [stepCheck,Bool.and_eq_true,decide_eq_true_eq] at hc
  have ha := hc.1
  obtain ⟨hn,hi,hj,hx,hw,he⟩ := ha
  have ht : (rightChild s c).weight = weight (rightSizes s c) := weight_R _ _ _ _ _ _ _
  rw [Node.splitCheck,split_left hn,split_right hn,weight_L,weight_L,ht]
  simp only [Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true]
  refine ⟨?_,?_⟩
  · have hl : (split s c).axes.length = (L s).extra.length := by
      by_cases h : s.h = 0 <;> simp [split,L,addRun,h]
    exact ⟨by change 2 ≤ 4; decide,show 4+2 ≤ s.n by omega,hi,hj,le_refl 0,hx,
      Nat.zero_le _,Or.inr (show 3≤4 by decide),Or.inl rfl,hl,hw,he⟩
  intro a ha
  by_cases h : s.h = 0
  · simp [split,h] at ha
  simp [split,h] at ha
  change a < s.n
  omega

abbrev Cubes := ∀ n t, 12 ≤ n → secantDim 3 n t = expectedDim 3 n t

def SplitRule : Prop := ∀ {u : Node} {v : Node.Step}, u.Valid → u.splitCheck v = true →
  (u.left v).Independent → (u.right v).Independent → u.Independent

theorem run_of_split (hsplit : SplitRule) {cs : List Cut}
    (hs : Cubes) (hc : runCheck s cs = true) (ht : (L (tail s cs)).Independent) :
    (L s).Independent := by
  induction cs generalizing s with
  | nil => exact ht
  | cons c cs ih =>
    rw [runCheck,Bool.and_eq_true] at hc
    have hv := hc.1
    rw [stepCheck,Bool.and_eq_true,decide_eq_true_eq] at hv
    obtain ⟨hk,hr⟩ := hv
    have hn := hk.1
    apply hsplit (valid_L (by omega)) (verified_split hc.1)
    · rw [split_left hn]
      exact ih hc.2 ht
    · rw [split_right hn]
      exact right hs hr

theorem run {cs : List Cut} (hs : Cubes)
    (hc : runCheck s cs = true) (ht : (L (tail s cs)).Independent) :
    (L s).Independent := run_of_split (fun hu hv hl hr => Node.split hu hv hl hr) hs hc ht

#print axioms run
#print axioms verified_split
#print axioms run_of_split
end TR31.FourBlock
