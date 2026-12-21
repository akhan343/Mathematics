module
public import SP03.PlaneNear
public import SP03.PlaneSupply
public import SP03.MatchingPair

/-! Adding the three support sizes gives the complete quartic as a lower bound. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Gauge.Plane
open Matrix


open Filter Topology Slice.Four
variable {m : ℕ} {U : ComplexMat m} {d : Idx m → ℂ}
variable {n k c : ℕ}

def ListOf (U : ComplexMat m) (c : ℕ) (P : ComplexMat m → Prop) :=
  ∃ X : Fin c → ComplexMat m, Function.Injective X ∧ ∀ i, Persists U (X i) ∧ P (X i)

def Size (k : ℕ) (X : ComplexMat m) : Prop :=
  ∃ S : choices m k, ∀ i, Hits X i ↔ i ∈ S.val

theorem Supplies.list (p : Supplies n c) (a : AlgebraicIndependent ℚ d) :
    ListOf (diagonal d) (c*m.choose n) (Size n) := by
  choose V h b using fun S : choices m n => p a S
  let I := Fin c × choices m n
  let F (i : I) := V i.2 i.1
  have v : Function.Injective F := by
    rintro ⟨i,S⟩ ⟨j,T⟩ e
    change V S i=V T j at e
    have w : S=T := by
      apply Subtype.ext
      ext k
      rw [← (b S i).2,← (b T j).2,e]
    subst T
    exact Prod.ext (h _ e) rfl
  let e : I ≃ Fin (c*m.choose n) := Fintype.equivFinOfCardEq (by
    simp [I,choices])
  refine ⟨F ∘ e.symm,v.comp e.symm.injective,fun j => ?_⟩
  simp only [Function.comp_apply,F]
  obtain ⟨⟨E,x,h,r⟩,g⟩ := b (e.symm j).2 (e.symm j).1
  exact ⟨r ▸ h.persists,_,g⟩

theorem four_list (a : AlgebraicIndependent ℚ d) :
    ListOf (diagonal d) (128*m.choose 4) FourRows := by
  obtain ⟨e⟩ := exact_centres a
  exact ⟨fun i => (e.symm i).val,Subtype.val_injective.comp e.symm.injective,fun i =>
    ⟨four_persists a _,(e.symm i).property.2.2⟩⟩

theorem size_unique {X : ComplexMat m} (h : Size n X) (g : Size k X) : n=k := by
  obtain ⟨S,f⟩ := h
  obtain ⟨T,j⟩ := g
  have l : S.val=T.val := Finset.ext fun i => (f i).symm.trans (j i)
  rw [← choices_size S,← choices_size T,l]

theorem four_le {X : ComplexMat m} (h : Size n X) (g : FourRows X) : 4 ≤ n := by
  obtain ⟨S,b⟩ := h
  obtain ⟨T,p⟩ := g
  have s : T.val ⊆ S.val := fun i t => (b i).mp (p ⟨i,t⟩)
  rw [← choices_size S,← choices_size T]
  exact Finset.card_le_card s

theorem ListOf.add {P Q : ComplexMat m → Prop} (h : ListOf U n P) (g : ListOf U k Q)
    (t : ∀ X, P X → Q X → False) : ListOf U (n+k) (fun X => P X ∨ Q X) := by
  obtain ⟨X,x,b⟩ := h
  obtain ⟨Y,y,c⟩ := g
  have a (i j) : X i ≠ Y j := fun e => t _ (b i).2 (e.symm ▸ (c j).2)
  let f : Fin n ⊕ Fin k ≃ Fin (n+k) := finSumFinEquiv
  refine ⟨Sum.elim X Y ∘ f.symm,(Matching.disjoint_sum x y a).comp f.symm.injective,fun i => ?_⟩
  unfold Function.comp
  rcases f.symm i with j|j
  · exact ⟨(b j).1,.inl (b j).2⟩
  · exact ⟨(c j).1,.inr (c j).2⟩

theorem ListOf.degree {P : ComplexMat m → Prop} (h : ListOf U n P) :
    n ≤ centreCount m 2 := by
  obtain ⟨X,h,p⟩ := h
  let W (i : Fin n) := {y | ∀ j, i ≠ j → dist y (flat (X i)) < dist y (flat (X j))}
  have near (i : Fin n) : W i ∈ 𝓝 (flat (X i)) := by
    change ∀ᶠ y in 𝓝 (flat (X i)), ∀ j, i ≠ j → dist y (flat (X i)) < dist y (flat (X j))
    apply eventually_all.mpr
    intro j
    by_cases a : i=j
    · exact Eventually.of_forall fun _ ne => (ne a).elim
    have u : flat (X i) ≠ flat (X j) := fun t => a (h (Matrix.ext fun k l => congrFun t (k,l)))
    have t : dist (flat (X i)) (flat (X i)) < dist (flat (X i)) (flat (X j)) := by
      rw [dist_self]; exact dist_pos.mpr u
    have e : ∀ᶠ y in 𝓝 (flat (X i)), dist y (flat (X i)) < dist y (flat (X j)) :=
      (isOpen_lt (continuous_id.dist continuous_const) (continuous_id.dist continuous_const)).mem_nhds t
    exact e.mono fun _ z _ => z
  have b := eventually_all.mpr fun i => (p i).1 (W i) (near i)
  obtain ⟨u,a,g⟩ := independent_near _ b
  choose Y w using g
  have k : Function.Injective Y := by
    intro i j t
    by_contra z
    have v := w i j z
    rw [t] at v
    exact lt_asymm v (w j i (Ne.symm z))
  obtain ⟨q⟩ := centre_spec (U:=matrixOf u) a 2
  simpa using Fintype.card_le_of_injective _ (q.injective.comp k)

def predicted (m : ℕ) := 12*m.choose 2+80*m.choose 3+128*m.choose 4

theorem combined (b : Supplies 2 12) (c : Supplies 3 80) (a : AlgebraicIndependent ℚ d) :
    ListOf (diagonal d) (predicted m) (fun X => (Size 2 X ∨ Size 3 X) ∨ FourRows X) := by
  have w := (b.list a).add (c.list a) (fun _ h u => by have := size_unique h u; omega)
  refine w.add (four_list a) ?_
  rintro X (h|h) f <;> have := four_le h f <;> omega

end SP03.Series.Gauge.Plane
end

