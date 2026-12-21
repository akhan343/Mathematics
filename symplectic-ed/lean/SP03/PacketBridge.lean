module
public import SP03.PacketLine

/-! Recursion across a singleton cut, retaining the entire generic degree on the other side. -/
@[expose] public section
noncomputable section
namespace SP03.Triple.Packets
open Matrix PrimeLift PrimeFiber Matching

variable {n l u t : ℕ}

theorem double (s : Supply (n+1) l) :
    offered 1 (n+3) ((n+2)*(8*l)) (fun X => ∃ i : Fin (n+2), tag i.succ.val X) := by
  apply options _ (fun _ _ e => Fin.succ_injective _ (Fin.ext e)) (fun i => i.succ.isLt)
  intro i d a
  obtain ⟨X,x,h⟩ := claim_pair s a i
  refine ⟨X,x,fun j => ⟨(h j).1,⟨0,i.succ,by simp,by simp,((h j).2 i).mpr rfl⟩,?_⟩⟩
  intro p q f g
  obtain rfl : p=0 := Fin.ext f
  cases q using Fin.cases with
  | zero => exact (g rfl).elim
  | succ q => rw [(h j).2,Fin.val_inj,Fin.succ_inj]

theorem mixed (s : Supply (n+1) l) (t : Fan.Front 2 n u) :
    bridges 1 (n+3) ((n+2)*(8*l)+(n+2).choose 2*u) := by
  refine forget (combine (double s) (Fan.options_all (by decide) t) ?_)
  rintro X ⟨i,v⟩ ⟨k,g⟩
  let f := Fan.includePair k
  have a (p) := (g (f p)).mpr ((Finset.equivFinOfCardEq k.property).symm p).property
  have e : (f 0).succ ≠ (f 1).succ := by
    intro w
    exact (show (0:Fin 2)≠1 by decide) ((Finset.equivFinOfCardEq k.property).symm.injective
      (Subtype.ext (Fin.succ_injective _ w)))
  exact two_hits (i:=0) rfl (Nat.succ_ne_zero _) (Nat.succ_ne_zero _) e (a 0) (a 1) v

theorem with_one (s : Supply (n+1) l) (u : bridges 1 (n+2) t) :
    Supply (n+2) (4*l+t) := by
  intro d a
  obtain ⟨X,x,f⟩ := claim_single s a
  obtain ⟨Y,y,g⟩ := u d a
  have dis (i j) : X i≠Y j := by
    intro e
    obtain ⟨p,q,h,k,w⟩ := (g j).2.1
    obtain rfl : p=0 := Fin.ext (by rw [Fin.val_zero]; omega)
    rw [← e] at w
    cases q using Fin.cases with
    | zero => simp at k
    | succ q => exact (f i).2 q w
  let v : Fin (4*l) ⊕ Fin t ≃ Fin (4*l+t) := finSumFinEquiv
  refine ⟨Sum.elim X Y ∘ v.symm,(disjoint_sum x y dis).comp v.symm.injective,fun i => ?_⟩
  unfold Function.comp
  rcases v.symm i with i|i
  · exact (f i).1
  · exact (g i).1

theorem three : Supply 3 544 :=
  with_one (n:=1) (l:=24) (diagonal_points 2) Asym.three_cross
theorem four : Supply 4 7360 := with_one (n:=2) three Asym.four_cross

theorem recursive (s : Supply n t) (r : Supply (n+1) l) :
    bridges 1 (n+3) ((n+2)*(8*l)+(n+2).choose 2*(64*t)) :=
  mixed r (fun _ a => Fan.at_front family a s)

end SP03.Triple.Packets
