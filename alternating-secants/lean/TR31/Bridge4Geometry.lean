module
public import TR31.Opening4Sound

/-! # A second cut for cubic residuals with few free lines -/
@[expose] public section
namespace TR31.Bridge4
open FourBlock
open Opening4 (copair_ok copair_length)
variable {n u w e z t h l y : ℕ}

def carried (n h t : ℕ) : Node.Runs := [(Y,h),(Node.pair 3 n,t)]

def cubic (n u w e h t l y : ℕ) : Node :=
  ⟨3,n,u,w,e-l-2*y,l,carried n h t ++ [(Node.copair 3 n,y)]⟩

def binary (n u w t l y : ℕ) : Node :=
  ⟨2,n,0,0,l+u,w+y,[([3,5],t)]⟩

def cubicSizes (n u w e h t l y : ℕ) : Sizes :=
  [(3*(n-3)+1,u),(n-2,w),(4,e-l-2*y),(1,l),(8,h),(1+(n-3)*2,t),(7,y)]

def binarySizes (n u w t l y : ℕ) : Sizes :=
  [(2*(n-2)+1,0),(n-2+1,0),(3,l+u),(1,w+y),(2,t)]

lemma cubic_sizes (hn : 6 ≤ n) :
    (cubic n u w e h t l y).sizes = cubicSizes n u w e h t l y := by
  simp [cubic,cubicSizes,Node.sizes,carried,show Y.length=8 by rfl,pair_length,
    copair_length (p:=3) (n:=n) (by omega),show n-3+1=n-2 by omega]

lemma cubic_valid (hn : 6 ≤ n) : (cubic n u w e h t l y).Valid := by
  refine ⟨show 0<3 by decide,show 3<n by omega,?_⟩
  intro g hg
  simp only [cubic,carried,List.cons_append,List.nil_append,List.mem_cons,
    List.not_mem_nil,or_false] at hg
  rcases hg with rfl|rfl|rfl
  · exact (Y_ok hn).valid
  · exact (pair_ok (n:=n) (by omega)).valid
  · exact copair_ok (by change 3+2 ≤ n; omega)

lemma binary_valid (hn : 6 ≤ n) : (binary n u w t l y).Valid := by
  refine ⟨show 0<2 by decide,show 2<n by omega,?_⟩
  intro g hg
  obtain rfl := List.mem_singleton.mp hg
  exact (OK.enlarge (show OK 2 3 [3,5] from ⟨by decide,by decide⟩) (by change 3 ≤ n; omega)).valid

lemma part_pair (hn : 6 ≤ n) (b : Bool) :
    Node.part n b (Node.pair 3 (n+1)) = if b then [3,5] else Node.pair 3 n := by
  have hp : OK 2 n [3,5] := OK.enlarge (show OK 2 3 [3,5] from ⟨by decide,by decide⟩) (by omega)
  rw [pair_succ (by omega : 3 ≤ n),show ∀ a c, Node.part n b (a++c) =
    Node.part n b a ++ Node.part n b c by intros; simp [Node.part]]
  rw [part_low b (fun x hx => ((pair_ok (n:=n) (by omega)).2 x hx).1),
    part_high b (fun x hx => (hp.2 x hx).1)]
  cases b <;> simp

lemma extras_cut (hn : 6 ≤ n) (h t : ℕ) :
    Orbit.Splits (Node.rest 3 (n+1) (carried (n+1) h t))
      (Node.Layer.toSpaces 3 n ⟨0,0,0,carried n h t⟩)
      (Node.Layer.toSpaces 2 n ⟨0,0,0,[([3,5],t)]⟩) := by
  have hv : Node.RunValid 3 (n+1) (carried (n+1) h t) := by
    intro g hg
    simp [carried] at hg
    rcases hg with rfl|rfl
    · exact (Y_ok (n:=n+1) (by omega)).valid
    · exact (pair_ok (n:=n+1) (by omega)).valid
  have hs := (Node.split_runs 2 n [n,n] _ rfl (by simp) hv).1
  have hl : Node.parts false [n,n] (carried (n+1) h t) = carried n h t := by
    change [(Node.part n false Y,h),(Node.part n false (Node.pair 3 (n+1)),t)] = _
    rw [part_low false (fun x hx => ((Y_ok hn).2 x hx).1),part_pair hn]
    rfl
  have hr : Node.parts true [n,n] (carried (n+1) h t) = [([],h),([3,5],t)] := by
    change [(Node.part n true Y,h),(Node.part n true (Node.pair 3 (n+1)),t)] = _
    rw [part_low true (fun x hx => ((Y_ok hn).2 x hx).1),part_pair hn]
    rfl
  rw [hl,hr] at hs
  apply hs.transport (Orbit.Preserves.refl _) (Orbit.Preserves.refl _)
  have ha : Node.rest 2 n [([],h),([3,5],t)] =
      Node.rest 2 n [([],h)] ++ Node.rest 2 n [([3,5],t)] := by
    simp [Node.rest,Node.expand]
  rw [ha]
  exact (Orbit.Preserves.nil _).append (Orbit.Preserves.refl _)

lemma split (hn : 12 ≤ n) (ht : 0<t) (hh : 0<h) (hl : l≤e) (hy : 0<y) (he : 2*y≤e-l) :
    Orbit.Splits (R (n+1) u w e z t h).without.spaces
      (cubic n u w e h t l y).spaces (binary n u w t l y).spaces := by
  have ha := Node.assemble (p:=2) (n:=n) (x:=0) (y:=y) (by decide) (by omega)
    (Or.inl rfl) (Or.inr (by omega)) u w (e-l-2*y) 0 0 l _ _ _
    (extras_cut (n:=n) (by omega) h t)
  rw [show e-l-2*y+l+2*y=e by omega] at ha
  simpa only [Node.assembled,Node.child,R,cubic,binary,Node.spaces_eq,Node.without,
    Node.T,Node.S,Node.B,Node.F,Node.addRun,Nat.mul_zero,Nat.zero_add,Nat.add_zero,ite_true,
    ite_eq_right (ne_of_gt hh),ite_eq_right (ne_of_gt hy),ite_eq_right (ne_of_gt ht),
    carried,List.cons_append,List.nil_append] using ha

lemma promoted (inp : Forest.Quartic.Inputs) (hn : 12 ≤ n)
    (hc : promote 3 n 8 (cubicSizes n u w e h t l y)) :
    (cubic n u w e h t l y).Independent := by
  rw [← cubic_sizes (by omega)] at hc
  apply arithmetic_promote (fun j => inp.cubic n j hn) (cubic_valid (by omega)) _ hc
  intro g hg
  simp only [cubic,carried,List.cons_append,List.nil_append,List.mem_cons,
    List.not_mem_nil,or_false] at hg
  rcases hg with rfl|rfl|rfl
  · exact Or.inr (Or.inl (le_refl 8))
  · exact Or.inr (Or.inr (Or.inl (pair_subset n)))
  · exact Or.inr (Or.inl ((copair_length (show 3 ≤ n by omega)).le.trans (by decide)))

#print axioms split
#print axioms promoted
end TR31.Bridge4
