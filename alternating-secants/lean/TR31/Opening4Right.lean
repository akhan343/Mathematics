module
public import TR31.Opening4Left

/-! # A symbolic second cut of the vertical part in degree three -/
@[expose] public section
namespace TR31.Opening4
open FourBlock
open Node (full full_lt)
variable {k n p : ℕ}

def vertical : List ℕ := [7,11,13,14,19,22,26,35,38,42,49,50]
def vNode (n A B h : ℕ) : Node := ⟨3,n,B,0,A,0,[(vertical,h)]⟩

lemma vertical_ok (hn : 6 ≤ n) : OK 3 n vertical :=
  OK.enlarge (show OK 3 6 vertical from ⟨by decide,by decide⟩) hn

lemma fresh_mask {x : ℕ} (hx : x < 2^n) (hb : Node.bits k x) :
    2^n+x < 2^(n+1) ∧ Node.bits (k+1) (2^n+x) := by
  obtain ⟨h,h'⟩ := fresh_bit hx
  refine ⟨h,?_⟩
  rw [Node.bits,h',Nat.add_mod_left,Nat.mod_eq_of_lt hx]
  simp [hb]

lemma full_bits (k : ℕ) : Node.bits k (full k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [show full (k+1) = 2^k+full k by
      have : 0 < (2:ℕ)^k := by positivity
      rw [full,full,pow_succ]; omega]
    exact (fresh_mask (full_lt le_rfl) ih).2

def core (k : ℕ) := [full (k+1),2^(k+1)+full k]

lemma core_ok (k : ℕ) : OK (k+1) (k+2) (core k) := by
  have hl := full_lt (p:=k+1) (n:=k+1) le_rfl
  refine ⟨by simp [core]; omega,?_⟩
  intro x hx
  simp only [core,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl
  · exact ⟨full_lt (by omega),full_bits _⟩
  · exact fresh_mask (n:=k+1) (x:=full k) (full_lt (by omega)) (full_bits _)

lemma high_mask {x : ℕ} (hx : x < 2^n) : x ||| 2^n = 2^n + x := by
  rw [Nat.or_comm]
  simpa using (Nat.two_pow_add_eq_or_of_lt hx 1).symm

lemma wings_succ (hn : k+2 ≤ n) : Node.pair (k+2) (n+1) =
    Node.pair (k+2) n ++ (core k).map (fun x => 2^n+x) := by
  rw [Node.pair,Node.pair,show n+1-(k+2)=(n-(k+2))+1 by omega,List.range_succ,List.flatMap_append,
    List.flatMap_singleton,Nat.add_sub_of_le hn]
  have h₁ : full (k+1) < 2^n := full_lt (by omega)
  have h₂ : full k < 2^(k+1) := full_lt (by omega)
  have h₃ : 2^(k+1)+full k < 2^n :=
    ((core_ok k).enlarge hn).2 _ (by simp [core]) |>.1
  rw [show k+2-1=k+1 by omega,show k+2-2=k by omega,high_mask h₁,high_mask h₂,high_mask h₃]
  rfl

lemma wings_ok (hn : k+2 ≤ n) : OK (k+2) n (Node.pair (k+2) n) := by
  induction n,hn using Nat.le_induction with
  | base =>
    rw [show Node.pair (k+2) (k+2) = [full (k+2)] by simp [Node.pair]]
    exact ⟨by simp,fun x hx => List.mem_singleton.mp hx ▸ ⟨full_lt le_rfl,full_bits _⟩⟩
  | succ n hn ih =>
    rw [wings_succ hn]
    exact ih.append ((core_ok k).enlarge hn)

lemma copair_ok (hp : p+2 ≤ n) :
    Binary.Valid p n (Node.copair p n) ∧ (Node.copair p n).Nodup := by
  let k := n-p-2
  have hk : n-p=k+2 := by omega
  have hv := (wings_ok (k:=k) (n:=n) (by omega)).valid
  have hc := Binary.valid_complement hv.1
  rw [show n-(k+2)=p by omega] at hc
  rw [Node.copair,hk]
  refine ⟨fun x hx => hc x (List.mem_reverse.mp hx),List.nodup_reverse.mpr (hv.2.map ?_)⟩
  intro x y hxy
  change (2^n-1) ^^^ x = (2^n-1) ^^^ y at hxy
  have hh := congrArg (fun t => (2^n-1) ^^^ t) hxy
  simpa [← Nat.xor_assoc] using hh

lemma copair_length (hp : p ≤ n) : (Node.copair p n).length = 1+p*2 := by
  simp [Node.copair,Binary.complement,Node.pair,List.length_flatMap,List.map_const',
    List.sum_replicate,Nat.add_comm 1,Nat.sub_sub_self hp]

variable {A B h l y z : ℕ}

def vChild (n A B h l y z : ℕ) : Node :=
  ⟨3,n,B,0,A-l-2*y,z,Node.addRun [(vertical,h)] (Node.copair 3 n) y⟩

def wChild (n B l y : ℕ) : Node := ⟨2,n,0,0,l+B,y,[]⟩

def vSizes (n A B h l y z : ℕ) : Sizes :=
  [(3*(n-3)+1,B),(n-3+1,0),(4,A-l-2*y),(1,z),(12,h)] ++ item 7 y

def wSizes (n B l y : ℕ) : Sizes := [(2*(n-2)+1,0),(n-2+1,0),(3,l+B),(1,y)]

lemma vSizes_eq (hn : 6 ≤ n) : (vChild n A B h l y z).sizes = vSizes n A B h l y z := by
  by_cases hy : y=0 <;> simp [vChild,vSizes,Node.sizes,Node.addRun,item,hy,
    copair_length (p:=3) (n:=n) (by omega),show vertical.length=12 by rfl]

lemma vValid (hn : 6 ≤ n) : (vChild n A B h l y z).Valid := by
  refine ⟨show 0<3 by decide,show 3<n by omega,?_⟩
  intro g hg
  have hm : g = (vertical,h) ∨ g=(Node.copair 3 n,y) := by
    by_cases hy : y=0 <;> simp [vChild,Node.addRun,hy] at hg <;> tauto
  rcases hm with rfl|rfl
  · exact (vertical_ok hn).valid
  · exact copair_ok (by change 3+2 ≤ n; omega)

lemma vSplit (hn : 15 ≤ n) (_hh : 0<h) (hl : l ≤ A) (hy : 2*y ≤ A-l) :
    Orbit.Splits (vNode (n+1) A B h).spaces (vChild n A B h l y l).spaces
      (wChild n B l y).spaces := by
  have he : Node.part n false vertical = vertical :=
    part_low false (fun x hx => ((vertical_ok (n:=n) (by omega)).2 x hx).1)
  have h₁ : Node.parts false [n] [(vertical,h)] = [(vertical,h)] := by
    change [(Node.part n false vertical,h)] = _
    rw [he]
  have hs := (Node.split_runs 2 n [n] [(vertical,h)] rfl (by simp) (by
      simp only [Node.RunValid,List.forall_mem_cons]
      exact ⟨(vertical_ok (by omega)).valid,fun _ ha => by contradiction⟩)).1
  rw [h₁] at hs
  have ht : Orbit.Splits (Node.rest 3 (n+1) [(vertical,h)])
      (Node.Layer.toSpaces 3 n ⟨0,0,0,[(vertical,h)]⟩)
      (Node.Layer.toSpaces 2 n ⟨0,0,0,[]⟩) :=
    hs.transport (Orbit.Preserves.refl _) (Orbit.Preserves.refl _) (Orbit.Preserves.nil _)
  have ha := Node.assemble (p:=2) (n:=n) (x:=0) (y:=y) (by decide) (by omega)
    (Or.inl rfl) (Or.inr (by omega)) B 0 (A-l-2*y) 0 0 l _ _ _ ht
  rw [show A-l-2*y+l+2*y=A by omega] at ha
  simpa only [Node.assembled,Node.child,vNode,vChild,wChild,Node.spaces_eq,
    Node.T,Node.S,Node.B,Node.F,Node.addRun,Nat.zero_add,Nat.add_zero,ite_true] using ha

def verticalOK (n A B h l y z : ℕ) : Bool :=
  decide (16 ≤ n ∧ 0<h ∧ l ≤ A ∧ 2*y ≤ A-l ∧ z ≤ l) &&
    threshold 3 (n-1) (vSizes (n-1) A B h l y z) &&
    threshold 2 (n-1) (wSizes (n-1) B l y)

def vw (n A B h l y z : ℕ) :=
  weight (vSizes (n-1) A B h l y z) + weight (wSizes (n-1) B l y)

lemma v_enlarge (hz : z ≤ l) {r : ℕ} (hv : (vChild n A B h l y z).lower r) :
    (vChild n A B h l y l).lower r := by
  rw [Node.lower_iff,vChild,Node.spaces_eq] at hv ⊢
  apply Orbit.Preserves.good _ hv
  unfold Node.blocks
  apply Orbit.Preserves.append _ (Orbit.Preserves.refl _)
  apply Orbit.Preserves.append (Orbit.Preserves.refl _)
  conv => rhs; rw [← Nat.add_sub_of_le hz,List.replicate_add]
  simpa only [List.append_nil] using
    (Orbit.Preserves.refl (List.replicate z (Binary.masks 3 n [Node.full 3]))).append
    (Orbit.Preserves.nil (List.replicate (l-z) (Binary.masks 3 n [Node.full 3])))

theorem right_lower_bound (hc : verticalOK n A B h l y z) :
    (vNode n A B h).lower (vw n A B h l y z) := by
  simp only [verticalOK,Bool.and_eq_true,decide_eq_true_eq] at hc
  obtain ⟨⟨⟨hn,hh,hl,hy,hz⟩,ha⟩,hb⟩ := hc
  obtain _|n := n
  · omega
  rw [Nat.add_sub_cancel,← vSizes_eq (by omega)] at ha
  have ha' := arithmetic_prefix (vValid (by omega)) ha
  have hB : (wChild n B l y).Valid :=
    ⟨show 0<2 by decide,show 2<n by omega,by simp [wChild]⟩
  have hb' := arithmetic_prefix hB hb
  have he := (vSplit (n:=n) (B:=B) (by omega) hh hl hy).good
    ((Node.lower_iff _ _).mp (v_enlarge hz ha')) ((Node.lower_iff _ _).mp hb')
  rw [Node.lower_iff,vw,Nat.add_sub_cancel,← vSizes_eq (by omega)]
  exact he

theorem v_allow (n A B h : ℕ) :
    Opening.allow (vNode n A B h).complement B A h (fun x => Opening.vertical 4 (full n ^^^ x))
      (fun x => Opening.near (full n ^^^ x) (full n ^^^ full (n-3))) := by
  simp only [Opening.allow,Bool.and_eq_true,decide_eq_true_eq,Bool.or_eq_true]
  refine ⟨⟨le_rfl,rfl,rfl,rfl⟩,Or.inl ⟨by simp [vNode,Node.complement],?_⟩⟩
  have hv : vertical.all (Opening.vertical 4) := by decide
  simp [vNode,Node.complement,Binary.complement,Node.full,List.all_reverse,
    Function.comp_def,← Nat.xor_assoc,hv]

#print axioms right_lower_bound
#print axioms v_allow
end TR31.Opening4
