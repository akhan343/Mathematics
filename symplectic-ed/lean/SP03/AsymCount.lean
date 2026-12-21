module
public import SP03.AsymAction

/-! Add the asymmetric orbits and insert the enlarged family in the two block counts. -/
@[expose] public section
noncomputable section
namespace SP03.Triple.Asym
open Matrix PrimeLift PrimeFiber Matching

abbrev Choice := Fin 4 × Bool × Bool × Mask

theorem new64 {d : D} (a : AlgebraicIndependent ℚ d) :
    ∃ Z : Fin 64 → ComplexMat 3, Function.Injective Z ∧
      ∀ i, Good d (Z i) ∧ Broad (Z i) ∧ Marked (Z i) := by
  obtain ⟨X,h,g⟩ := four a
  let A : Choice → ComplexMat 3 := fun (i,t,b,u) => action t b u (X i)
  have inj : Function.Injective A := by
    rintro ⟨i,t,b,u⟩ ⟨j,s,c,v⟩ e
    change action t b u (X i) = action s c v (X j) at e
    have l := congrArg (fun M => M first first) e
    rw [center,center] at l
    obtain rfl : i=j := h l
    obtain ⟨rfl,rfl,rfl⟩ := recover (g i).2 e
    rfl
  let v : Choice ≃ Fin 64 := Fintype.equivFinOfCardEq (by simp [Choice,Mask])
  refine ⟨A ∘ v.symm,inj.comp v.symm.injective,fun l => ?_⟩
  unfold Function.comp
  rcases v.symm l with ⟨i,t,b,u⟩
  exact ⟨action_good (g i).1 _ _ _,action_shape (g i).2 _ _ _⟩

theorem old320 {d : D} (a : AlgebraicIndependent ℚ d) :
    ∃ Z : Fin 320 → ComplexMat 3, Function.Injective Z ∧
      ∀ i, Good d (Z i) ∧ Broad (Z i) ∧ ¬ Marked (Z i) := by
  obtain ⟨X,x,h⟩ := supply256 a
  obtain ⟨Y,y,g⟩ := Dense.supply64_marked a
  have e (i j) : X i ≠ Y j := by
    intro b
    apply (h i).2.2
    rw [b]
    exact (g j).2.2.1
  let v : Fin 256 ⊕ Fin 64 ≃ Fin 320 := finSumFinEquiv
  refine ⟨Sum.elim X Y ∘ v.symm,(disjoint_sum x y e).comp v.symm.injective,fun i => ?_⟩
  unfold Function.comp
  rcases v.symm i with i|i
  · exact ⟨(h i).1,(h i).2.1,fun z => (h i).2.2 z.1⟩
  · exact ⟨(g i).1,(g i).2.1,fun z => z.2 (g i).2.2.2⟩

theorem supply : Family 384 := by
  intro d a
  obtain ⟨X,x,h⟩ := old320 a
  obtain ⟨Y,y,g⟩ := new64 a
  have e (i j) : X i ≠ Y j := by
    intro b
    apply (h i).2.2
    rw [b]
    exact (g j).2.2
  let v : Fin 320 ⊕ Fin 64 ≃ Fin 384 := finSumFinEquiv
  refine ⟨Sum.elim X Y ∘ v.symm,(disjoint_sum x y e).comp v.symm.injective,fun i => ?_⟩
  unfold Function.comp
  rcases v.symm i with i|i
  · exact ⟨(h i).1,(h i).2.1⟩
  · exact ⟨(g i).1,(g i).2.1⟩

theorem wide : offered 1 3 384 Broad := by
  intro d a
  obtain ⟨X,i,h⟩ := supply a
  exact ⟨X,i,fun j => ⟨(h j).1,⟨0,1,by decide,by decide,(h j).2 0⟩,(h j).2⟩⟩

theorem three_cross : bridges 1 3 448 := by
  refine forget (combine (away (m:=1) 1 1 (by decide) (by decide)) wide ?_)
  rintro X ⟨i,t⟩ g
  exact two_hits (i:=0) rfl (by decide) (by decide) (by decide) (g 0) (g 1) t

theorem rank_three : 544 ≤ edDegree 3 := by
  have b := count_bridges (n:=1) three_cross
  rw [show 1+1=2 by decide,rank_two_degree] at b
  exact b

theorem four_cross : bridges 1 4 5184 := cross (n:=384) supply

theorem rank_four_step : 4*edDegree 3+5184 ≤ edDegree 4 :=
  count_bridges (n:=2) four_cross

theorem rank_four : 7360 ≤ edDegree 4 := by
  have := rank_three
  have := rank_four_step
  omega

theorem bounds {d e : ℕ} (s : GenericCount 3 d) (t : GenericCount 4 e) :
    544 ≤ d ∧ 4*d+5184 ≤ e ∧ 7360 ≤ e := by
  rw [← generic_iff_degree.mp s,← generic_iff_degree.mp t]
  exact ⟨rank_three,rank_four_step,rank_four⟩

end SP03.Triple.Asym
