module
public import TR31.FourBlockMasks
public import TR31.OpeningSpec

/-! Symbolic membership and size checks for the horizontal part of the
first cut in degree four. A last group may use a prefix of the masks. -/

@[expose] public section
namespace TR31.FourBlock
open Opening (horizontal near other)
variable {n x a : ℕ}

lemma near_above (hx : x < 2^n) (ha : a < 2^n) (h : x &&& a = x) :
    near (2^n+x) a = true := by
  have he : 2^n+x = 2^n ||| x := by simpa using Nat.two_pow_add_eq_or_of_lt hx 1
  have ht : (2^n+x) ^^^ ((2^n+x) &&& a) = 2^n := by
    rw [he]
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases hi : n = i
    · subst i
      simp [Nat.testBit_xor,Nat.testBit_and,Nat.testBit_or,
        Nat.testBit_lt_two_pow hx,Nat.testBit_lt_two_pow ha]
    have hb := congrArg (fun y => Nat.testBit y i) h
    simp only [Nat.testBit_and] at hb
    simp [Nat.testBit_xor,Nat.testBit_and,Nat.testBit_or,hi,hb]
  simp [near,ht,Nat.log2_two_pow]

theorem horizontal_X (hn : 6 ≤ n) : (X n).all (horizontal 4) = true := by
  induction n,hn using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [X_succ hn,List.all_append,ih,Bool.true_and,List.all_eq_true]
    intro y hy
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
    have ht : ∀ z ∈ Y, z &&& Node.full 4 = z ∨ z &&& other 4 = z := by decide
    have hl := ((Y_ok hn).2 x hx).1
    have hr := Nat.pow_le_pow_right (n:=2) (by decide) hn
    rw [horizontal,Bool.or_eq_true]
    rcases ht x hx with h|h
    · exact Or.inl (near_above hl (lt_of_lt_of_le (by decide) hr) h)
    · exact Or.inr (near_above hl (lt_of_lt_of_le (by decide) hr) h)

theorem allow_le (s : State) {A B C : ℕ} (hn : 6 ≤ s.n) (hf : s.f = 0)
    (ha : s.A ≤ A) (hb : s.B = B) (hh : s.h ≤ C) :
    Opening.allow (L s) A B C (horizontal 4) (fun x => near x (Node.full 4)) = true := by
  by_cases h : s.h = 0 <;> simp [Opening.allow,L,Node.addRun,h,hf,ha,hb,hh,horizontal_X hn]

theorem allow (s : State) (hn : 12 ≤ s.n) (hf : s.f = 0) :
    Opening.allow (L s) s.A s.B s.h (horizontal 4) (fun x => near x (Node.full 4)) = true :=
  allow_le s (by omega) hf le_rfl rfl le_rfl

theorem weight_formula (s : State) : (L s).weight =
    (4*(s.n-4)+1)*s.A + (s.n-4+1)*s.B + s.f + (14+(s.n-6)*8)*s.h := by
  rw [weight_L]
  by_cases h : s.h = 0 <;> simp [weight,ls,item,h,add_assoc]

def clip (s : State) (k : ℕ) : Node :=
  { L s with extra := Node.addRun (L s).extra ((X s.n).take k) 1 }

theorem valid_clip (s : State) (k : ℕ) (hn : 6 ≤ s.n) : (clip s k).Valid := by
  have hv : (L s).Valid := valid_L hn
  refine ⟨hv.1,hv.2.1,?_⟩
  intro y hy
  simp only [clip,Node.addRun,one_ne_zero,ite_false,List.mem_append,List.mem_singleton] at hy
  rcases hy with h|rfl
  · exact hv.2.2 y h
  have hg := (X_ok hn).valid
  exact ⟨fun x hx => hg.1 x (List.take_subset _ _ hx),hg.2.sublist (List.take_sublist _ _)⟩

theorem weight_clip (s : State) (k : ℕ) : (clip s k).weight =
    (L s).weight + min k (14+(s.n-6)*8) := by
  simp [clip,Node.weight,Node.sizes,Node.addRun,List.map_append,X_length,add_assoc]

theorem allow_clip (s : State) (k : ℕ) {A B C : ℕ} (hn : 6 ≤ s.n) (hf : s.f = 0)
    (ha : s.A ≤ A) (hb : s.B = B) (hh : s.h+1 ≤ C) :
    Opening.allow (clip s k) A B C (horizontal 4) (fun x => near x (Node.full 4)) = true := by
  have ht : ((X s.n).take k).all (horizontal 4) = true :=
    List.all_eq_true.mpr fun _ hx => List.all_eq_true.mp (horizontal_X hn) _ (List.take_subset _ _ hx)
  by_cases h : s.h = 0
  · rw [h] at hh
    simp [Opening.allow,clip,L,Node.addRun,h,hf,ha,hb,hh,ht]
  simp [Opening.allow,clip,L,Node.addRun,h,hf,ha,hb,hh,horizontal_X hn,ht]

#print axioms allow
#print axioms weight_formula
#print axioms valid_clip
#print axioms weight_clip
#print axioms allow_clip
end TR31.FourBlock
