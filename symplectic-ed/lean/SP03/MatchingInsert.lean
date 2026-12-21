module
public import SP03.MatchingBridge

/-! Adding a tile within the first side while keeping a witness of crossing in the remainder. -/
@[expose] public section
noncomputable section
namespace SP03.Matching
open Matrix
variable {m n : ℕ}

variable {k r t l p : ℕ}
theorem tail_hit (X : ComplexMat m) (Y : ComplexMat n) (i j : Fin n) :
    hit (block X Y) (i.natAdd m) (j.natAdd m) ↔ hit Y i j := by
  unfold hit
  change block X Y (right m n (.inl i)) (right m n (.inl j)) ≠ 0 ∨
    block X Y (right m n (.inl i)) (right m n (.inr j)) ≠ 0 ↔ _
  simp [right,block_apply]

theorem introduce {P : ComplexMat m → Prop}
    (h : Tiles m r P) (s : bridges k n t) (e : Fin (m+n) ≃ Fin l)
    (cut : ∀ i : Fin n, (e (i.natAdd m)).val < m+k ↔ i.val < k)
    (key : ∀ X : ComplexMat m, P X → ∀ Y : ComplexMat n, tag p (place e (block X Y))) :
    offered (m+k) l (r*t) (tag p) := by
  intro d a
  have u := a.comp _ (both e).injective
  obtain ⟨X,x,z⟩ := h _ (u.comp (left m n) ((mergeIdx m n).injective.comp Sum.inl_injective))
  obtain ⟨Y,y,g⟩ := s _ (u.comp (right m n) ((mergeIdx m n).injective.comp Sum.inr_injective))
  let E := (finProdFinEquiv (m:=r) (n:=t)).symm
  refine ⟨fun i => place e (block (X (E i).1) (Y (E i).2)),?_,?_⟩
  · intro i j h
    obtain ⟨v,q⟩ := block_inj.mp ((place e).injective h)
    exact E.injective (Prod.ext (x v) (y q))
  intro i
  obtain ⟨c,o,p⟩ := z (E i).1
  obtain ⟨b,⟨i',j,u',v',w⟩,_⟩ := g (E i).2
  exact ⟨place_good (join u c b o),⟨_,_,(cut i').mpr u',not_lt.mp (fun z => (not_lt.mpr v') ((cut j).mp z)),
      (place_hit _ _ _ _).mpr ((tail_hit _ _ _ _).mpr w)⟩,key _ p _⟩

theorem add_single (h : bridges k n t) (w : 1+n=l) :
    offered (k+1) l (4*t) (tag 0) := by
  rw [Nat.add_comm k]
  let e := finCongr w
  apply introduce tiles_one h e
  · intro i
    change 1+i.val < 1+k ↔ _
    omega
  · intro X _ Y i j r ne
    have a : i=e (slot 1 n 0) := Fin.ext r
    subst i
    obtain ⟨j,rfl⟩ := e.surjective j
    rw [place_hit]
    constructor
    · intro l
      obtain ⟨b,rfl⟩ := only_inside X Y 0 j l
      rw [Subsingleton.elim b 0]
      rfl
    · exact fun t => (ne t).elim

theorem add_pair (h : bridges k n t) (w : 2+n=l)
    (i : Fin l) (pos : i.val ≠ 0) (small : i.val < k+2) :
    offered (k+2) l (8*t) (tag i.val) := by
  let j : Fin l := ⟨1,by omega⟩
  let e := (finCongr w).trans (Equiv.swap j i)
  rw [Nat.add_comm k]
  apply introduce tiles_two h e
  · intro q
    simp only [e,Equiv.trans_apply,Equiv.swap_apply_def,finCongr_apply]
    have u : j.val=1 := rfl
    have v : (Fin.cast w (q.natAdd 2)).val=2+q.val := rfl
    split_ifs with z t
    · have z' := congrArg Fin.val z
      omega
    · have t' := congrArg Fin.val t
      omega
    · omega
  intro X q Y
  let f := e ∘ slot 2 n
  have a : (f 0).val=0 := by
    have u : (finCongr w) (slot 2 n 0) ≠ j := by
      intro h
      exact zero_ne_one (congrArg Fin.val h : (0:ℕ)=1)
    have v : (finCongr w) (slot 2 n 0) ≠ i :=
      fun h => pos (congrArg Fin.val h.symm)
    simp only [f,Function.comp,e,Equiv.trans_apply,Equiv.swap_apply_of_ne_of_ne u v]
    rfl
  have b : f 1=i := Equiv.swap_apply_left j i
  rw [← show (f 1).val=i.val from congrArg _ b]
  refine tag_pair a ((place_hit e _ _ _).mpr ((inside _ _ _ _).mpr q)) ?_
  intro l z
  obtain ⟨l,rfl⟩ := e.surjective l
  obtain ⟨u,rfl⟩ := only_inside X Y 0 l ((place_hit _ _ _ _).mp z)
  exact ⟨u,rfl⟩

end SP03.Matching
