module
public import TR31.FourBlockCheck
public import TR31.NodeValid

/-! The two tangent balls on six axes and their common tail on new axes. -/

@[expose] public section
namespace TR31.FourBlock
variable {p n y w b z t h : ℕ} {s : State}

lemma X_length (n : ℕ) : (X n).length = 14+(n-6)*8 := by
  simp [X,X6,Y,List.length_flatMap,List.map_const',List.sum_replicate]
  omega

lemma pair_length (n : ℕ) : (Node.pair 3 n).length = 1+(n-3)*2 := by
  simp [Node.pair,List.length_flatMap,List.map_const',List.sum_replicate,Nat.add_comm 1]

lemma sizes_L (s : State) : (L s).sizes = ls s := by
  by_cases hh : s.h = 0 <;> simp [L,ls,item,Node.sizes,Node.addRun,hh,X_length]

lemma sizes_R (n y w b z t h : ℕ) : (R n y w b z t h).sizes = rs n y w b z t h := by
  by_cases hh : h = 0 <;> by_cases ht : t = 0 <;>
    simp [R,rs,item,Node.sizes,Node.addRun,hh,ht,pair_length,show Y.length=8 by rfl]

lemma weight_L (s : State) : (L s).weight = weight (ls s) := by
  rw [Node.weight,sizes_L]; rfl

lemma weight_R (n y w b z t h : ℕ) : (R n y w b z t h).weight = weight (rs n y w b z t h) := by
  rw [Node.weight,sizes_R]; rfl

def OK (p n : ℕ) (g : List ℕ) : Prop :=
  g.Nodup ∧ ∀ x ∈ g, x < 2^n ∧ Node.bits p x = true

lemma OK.valid {g : List ℕ} (hg : OK p n g) : Binary.Valid p n g ∧ g.Nodup :=
  ⟨fun x hx => ⟨(hg.2 x hx).1,Node.bits_card (hg.2 x hx).2 (hg.2 x hx).1⟩,hg.1⟩

lemma OK.enlarge {g : List ℕ} {m : ℕ} (hg : OK p m g) (hm : m ≤ n) : OK p n g :=
  ⟨hg.1,fun x hx => ⟨(hg.2 x hx).1.trans_le (Nat.pow_le_pow_right (by decide) hm),
    (hg.2 x hx).2⟩⟩

lemma fresh_bit {x : ℕ} (hx : x < 2^n) :
    2^n+x < 2^(n+1) ∧ (2^n+x).log2 = n := by
  have hl : 2^n+x < 2^(n+1) := by rw [pow_succ]; omega
  exact ⟨hl,(Nat.log2_eq_iff (by omega)).mpr ⟨by omega,hl⟩⟩

lemma OK.append {g c : List ℕ} (hg : OK (p+1) n g) (hc : OK p n c) :
    OK (p+1) (n+1) (g ++ c.map fun x => 2^n+x) := by
  constructor
  · apply List.nodup_append.mpr
    refine ⟨hg.1,hc.1.map (fun _ _ => Nat.add_left_cancel),?_⟩
    intro a ha b hb
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hb
    exact ne_of_lt ((hg.2 a ha).1.trans_le (Nat.le_add_right _ _))
  · intro a ha
    rcases List.mem_append.mp ha with ho|hf
    · exact (hg.enlarge n.le_succ).2 a ho
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hf
    obtain ⟨hl,he⟩ := fresh_bit (hc.2 x hx).1
    refine ⟨hl,?_⟩
    rw [Node.bits,he,Nat.add_mod_left,Nat.mod_eq_of_lt (hc.2 x hx).1]
    simp [(hc.2 x hx).2]

lemma Y_ok (hn : 6 ≤ n) : OK 3 n Y := by
  exact OK.enlarge (show OK 3 6 Y from ⟨by decide,by decide⟩) hn

lemma X_succ (hn : 6 ≤ n) : X (n+1) = X n ++ Y.map fun x => 2^n+x := by
  rw [X,show n+1-6=(n-6)+1 by omega,List.range_succ,List.flatMap_append,
    List.flatMap_singleton,← List.append_assoc,Nat.add_sub_of_le hn]
  rfl

lemma X_ok (hn : 6 ≤ n) : OK 4 n (X n) := by
  induction n,hn using Nat.le_induction with
  | base => exact ⟨by decide,by decide⟩
  | succ n hn ih =>
    rw [X_succ hn]
    exact ih.append (Y_ok hn)

lemma pair_succ (hn : 3 ≤ n) :
    Node.pair 3 (n+1) = Node.pair 3 n ++ [3,5].map (fun x => 2^n+x) := by
  rw [Node.pair,show n+1-3=(n-3)+1 by omega,List.range_succ,List.flatMap_append,
    List.flatMap_singleton,Nat.add_sub_of_le hn]
  have h (x : ℕ) (hx : x < 8) : x ||| 2^n = 2^n+x := by
    rw [Nat.or_comm]
    simpa using (Nat.two_pow_add_eq_or_of_lt (hx.trans_le
      (show 8 ≤ 2^n from Nat.pow_le_pow_right (n:=2) (i:=3) (by decide) hn)) 1).symm
  rw [show Node.full (3-1) = 3 by decide,
    show Node.full (3-2) ||| 2^(3-1) = 5 by decide,h 3 (by decide),h 5 (by decide)]
  rfl

lemma pair_ok (hn : 3 ≤ n) : OK 3 n (Node.pair 3 n) := by
  induction n,hn using Nat.le_induction with
  | base => exact ⟨by decide,by decide⟩
  | succ n hn ih =>
    rw [pair_succ hn]
    exact ih.append (OK.enlarge (show OK 2 3 [3,5] from ⟨by decide,by decide⟩) hn)

lemma pair_subset (n : ℕ) : Node.pair 3 n ⊆ Node.tangent 3 n := by
  intro a ha
  rcases List.mem_cons.mp ha with rfl|ha
  · exact List.mem_cons_self
  obtain ⟨j,hj,hm⟩ := List.mem_flatMap.mp ha
  refine List.mem_cons.mpr (Or.inr (List.mem_flatMap.mpr ⟨j,hj,?_⟩))
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl
  · exact List.mem_map.mpr ⟨2,by decide,rfl⟩
  · exact List.mem_map.mpr ⟨1,by decide,rfl⟩

lemma valid_L (hn : 6 ≤ s.n) : (L s).Valid := by
  refine ⟨show 0<4 by decide,show 4<s.n by omega,?_⟩
  intro a ha
  by_cases hh : s.h = 0
  · simp [L,Node.addRun,hh] at ha
  simp [L,Node.addRun,hh] at ha
  subst a
  exact (X_ok hn).valid

lemma valid_R (hn : 6 ≤ n) : (R n y w b z t h).Valid := by
  refine ⟨show 0<3 by decide,show 3<n by omega,?_⟩
  intro a ha
  have hm : a = (Y,h) ∨ a = (Node.pair 3 n,t) := by
    by_cases hh : h = 0 <;> by_cases ht : t = 0 <;>
      simp [R,Node.addRun,hh,ht] at ha <;> tauto
  rcases hm with rfl|rfl
  · exact (Y_ok hn).valid
  · exact (pair_ok (n:=n) (by omega)).valid

#print axioms valid_L
#print axioms valid_R
end TR31.FourBlock
