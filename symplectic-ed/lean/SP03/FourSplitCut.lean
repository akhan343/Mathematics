module
public import SP03.TriangleTotal

/-! Counting all roots on proper block cuts of an independent diagonal. -/
@[expose] public section
noncomputable section
namespace SP03.Triple.FourSplit
open Matrix Matching Census PrimeLift PrimeFiber
variable {m n t : ℕ} {d : Idx 4 → ℂ}

theorem filled {a : Idx m → ℂ} (v : AlgebraicIndependent ℚ a) (h : m ≤ 3)
    (z : edDegree m=t) (X : Fin t → ComplexMat m) (k : Function.Injective X)
    (g : ∀ i, Good a (X i)) {Y : ComplexMat m} (y : critical (diagonal a) Y) :
    ∃ i, X i=Y := by
  let := finite_diag h v
  let f (i) : Fiber a := ⟨X i,(g i).1⟩
  have inj : Function.Injective f := fun _ _ e => k (congrArg Subtype.val e)
  have b := (upper h v).trans_eq z
  have l : t ≤ Nat.card (Fiber a) := by simpa using Nat.card_le_card_of_injective f inj
  let e := Finite.equivFinOfCardEq (α:=Fiber a) (le_antisymm b l)
  obtain ⟨i,u⟩ := Finite.surjective_of_injective (e.injective.comp inj) (e ⟨Y,y⟩)
  exact ⟨i,congrArg Subtype.val (e.injective u)⟩

theorem all_good {a : Idx m → ℂ} (v : AlgebraicIndependent ℚ a) (h : m ≤ 3)
    (z : edDegree m=t) (s : Supply m t) {Y : ComplexMat m} (y : critical (diagonal a) Y) :
    Good a Y := by
  obtain ⟨X,k,g⟩ := s a v
  obtain ⟨i,rfl⟩ := filled v h z X k g y
  exact g _

theorem all_tiles {a : Idx m → ℂ} (v : AlgebraicIndependent ℚ a) (h : m ≤ 3)
    (z : edDegree m=t) (s : Tiles m t (fun _ => True)) {Y : ComplexMat m}
    (y : critical (diagonal a) Y) : Good a Y ∧ Mobile Y := by
  obtain ⟨X,k,g⟩ := s a v
  obtain ⟨i,rfl⟩ := filled v h z X k (fun i => (g i).1) y
  exact ⟨(g i).1,(g i).2.1⟩

theorem card_three {a : Idx 3 → ℂ} (v : AlgebraicIndependent ℚ a) :
    Nat.card (Fiber a) = 544 :=
  le_antisymm ((upper (by decide) v).trans_eq Triangle.ed_three)
    (Census.lower Packets.three (by decide) v)

theorem one_three (v : AlgebraicIndependent ℚ d) :
    count d (Cuts 1 3) = 2176 ∧
    ∀ X : Fiber d, Cuts 1 3 X.val → Good d X.val := by
  constructor
  · rw [product (m:=1) (n:=3) (Q:=fun _ => True) (fun _ t => t)
      (fun A B => iff_true_intro ((cut_iff (m:=1) (n:=3) _).mpr ⟨A,B,rfl⟩)),count_all,
      card_small (by decide) (leftAI (m:=1) (n:=3) v),
      card_three (rightAI (m:=1) (n:=3) v),rank_one_degree]
  rintro ⟨X,h⟩ q
  obtain ⟨A,B,e⟩ := (cut_iff (m:=1) (n:=3) X).mp q
  subst X
  obtain ⟨a,b⟩ := (Census.together (m:=1) (n:=3)).mp h
  have l := all_tiles (leftAI (m:=1) (n:=3) v) (by decide) rank_one_degree tiles_one a
  have r := all_good (rightAI (m:=1) (n:=3) v) (by decide) Triangle.ed_three Packets.three b
  exact Matching.join (m:=1) (n:=3) v l.1 r l.2

theorem two_two (v : AlgebraicIndependent ℚ d) :
    count d (Cuts 2 2) = 576 ∧
    ∀ X : Fiber d, Cuts 2 2 X.val → Good d X.val := by
  constructor
  · rw [count_cut (m:=2) (n:=2) (by decide) (by decide) v,rank_two_degree]
  rintro ⟨X,h⟩ q
  obtain ⟨A,B,e⟩ := (cut_iff (m:=2) (n:=2) X).mp q
  subst X
  obtain ⟨a,b⟩ := (Census.together (m:=2) (n:=2)).mp h
  have l := all_tiles (leftAI (m:=2) (n:=2) v) (by decide) rank_two_degree Packets.two a
  have r := all_tiles (rightAI (m:=2) (n:=2) v) (by decide) rank_two_degree Packets.two b
  exact Matching.join (m:=2) (n:=2) v l.1 r.1 l.2

end SP03.Triple.FourSplit
end
