module
public import SP03.Ramification
public import MathlibExt.FieldTheory.PuiseuxTheorem

/-! The generic critical scheme on the punctured scalar family has the
same point set in the Puiseux subfield and in the full Hahn field. -/
@[expose] public section
noncomputable section
namespace SP03.Series
open Matrix HahnSeries
open scoped Nat
variable {m : ℕ}

def puiseux (x : F) : Prop :=
  ∃ n : ℕ, 0 < n ∧ ∀ q : ℚ, x.coeff q ≠ 0 → ∃ k : ℤ, q = (k:ℚ)/(n:ℚ)

theorem entries_puiseux {U : ComplexMat m} (a : AlgebraicIndependent ℚ (flat U))
    {X : Mat m F} (c : critical (rescaled U) X) (i j : Idx m) :
    puiseux (X i j) := by
  refine ⟨(edDegree m)!,Nat.factorial_pos _,fun q nq => ?_⟩
  obtain ⟨k,h⟩ := common_denominator a c i j q nq
  exact ⟨k,(eq_div_iff (by positivity)).mpr ((mul_comm ..).trans h)⟩

theorem critical_descent (P : Subfield F) (hp : ∀ y : F, puiseux y → y ∈ P)
    {U : ComplexMat m} (a : AlgebraicIndependent ℚ (flat U)) :
    ∃ V : Mat m P, P.subtype.mapMatrix V = rescaled U ∧
      Function.Bijective (fun x : {Y // critical V Y} =>
        (⟨P.subtype.mapMatrix x.val,by
          have h := (critical_embedding P.subtype _ _).mp x.property
          exact h⟩ : {X // critical (P.subtype.mapMatrix V) X})) := by
  have single_mem (k : ℤ) (z : ℂ) : single (k:ℚ) z ∈ P := by
    apply hp
    refine ⟨1,by decide,fun q h => ⟨k,?_⟩⟩
    by_cases l : q = (k:ℚ)
    · simp [l]
    · simp [l] at h
  have s : parameter ∈ P := by simpa [parameter] using single_mem 1 1
  have b (i j : Idx m) : rescaled U i j ∈ P := by
    apply P.mul_mem (P.inv_mem s)
    simpa using! single_mem 0 (U i j)
  let V : Mat m P := of fun i j => ⟨_,b i j⟩
  have e : P.subtype.mapMatrix V = rescaled U := rfl
  refine ⟨V,e,?_,?_⟩
  · intro x y h
    exact Subtype.ext (Matrix.map_injective P.subtype.injective (congrArg Subtype.val h))
  · intro x
    have c : critical (rescaled U) x.val := x.property
    let Y : Mat m P := of fun i j => ⟨x.val i j,hp _ (entries_puiseux a c i j)⟩
    have t : critical V Y := (critical_embedding P.subtype V Y).mpr x.property
    exact ⟨⟨Y,t⟩,rfl⟩

theorem puiseux_fiber :
    ∃ P : Subfield F, IsAlgClosed P ∧
      Nonempty (P ≃+* AlgebraicClosure (LaurentSeries ℂ)) ∧
      (∀ x : F, x ∈ P ↔ puiseux x) ∧
      ∀ (m : ℕ) (U : ComplexMat m), AlgebraicIndependent ℚ (flat U) →
        ∃ V : Mat m P, P.subtype.mapMatrix V = rescaled U ∧
          Nonempty ({X // critical V X} ≃ Fin (edDegree m)) ∧
          ∀ X, critical (rescaled U) X →
            ∃! Y : Mat m P, critical V Y ∧ P.subtype.mapMatrix Y = X := by
  obtain ⟨_,⟨_,P,_,e,_,den,mem,_⟩,_⟩ := MetaMathlibExt.puiseux_theorem (K:=ℂ)
  refine ⟨P,IsAlgClosed.of_ringEquiv _ _ e.symm,⟨e⟩,
    fun x => ⟨fun h => den ⟨x,h⟩,mem x⟩,?_⟩
  intro m U a
  obtain ⟨V,hV,b⟩ := critical_descent P mem a
  obtain ⟨g⟩ := count a
  rw [← hV] at g
  refine ⟨V,hV,⟨(Equiv.ofBijective _ b).trans g⟩,?_⟩
  intro X c
  rw [← hV] at c
  obtain ⟨y,d⟩ := b.2 ⟨X,c⟩
  have h : P.subtype.mapMatrix y.val = X := congrArg Subtype.val d
  exact ⟨y.val,⟨y.property,h⟩,fun Y hy =>
    Matrix.map_injective P.subtype.injective (hy.2.trans h.symm)⟩

end SP03.Series
end
