module
public import SP03.AffineCeilRank

/-! Sharp upper test on the common fixed locus of transpose and mirror.
The modular ranks and boundary functionals in AFFINE_CEIL.md are external. -/
@[expose] public section
noncomputable section
namespace SP03.Triple.FourSplit.AffineCeil
open Matrix Matching Census PrimeLift PrimeFiber Module

variable {d : I₄ → ℂ} {S : Rows}

theorem carries (g h : Masks) (X : M) (b : spin h X = X) :
    spin h (spin g X) = spin g X := by
  rw [← spin_add,add_comm,spin_add,b]

/-- The conclusion also applies to a list containing singular points. -/
theorem no_nine (v : AlgebraicIndependent ℚ d) (h : Test d S)
    (X : Fin 9 → M) (joint : ∀ i, Joint d (X i)) (free : ∀ i, loose (X i))
    (disjoint : ∀ i j g, spin g (X j) = X i → j=i) : False := by
  obtain ⟨Z,z,t⟩ := pair_orbits v
  have w (j) : spin (tag j) (Z j) = Z j := (t j _).mpr (Or.inr rfl)
  apply no_twelve h (Y:=Sum.elim X Z)
  constructor
  · rintro (i|j)
    · exact joint i
    exact z j
  · rintro (i|i) (j|j) g e
    · exact congrArg Sum.inl (disjoint i j g e)
    · have k := carries g _ _ (w j)
      change spin g (Z j) = X i at e
      rw [e] at k
      exact (tags.2.1 j (free i _ k)).elim
    · change spin g (X j) = Z i at e
      exact (tags.2.1 i (loose_spin g (free j) _ (by rw [e]; exact w i))).elim
    · have k := carries g _ _ (w j)
      change spin g (Z j) = Z i at e
      rw [e] at k
      exact congrArg Sum.inr (tags.1 (((t i _).mp k).resolve_left (tags.2.1 j)))
  · rintro (i|j) g e
    · rw [free i _ e]
      simp [chi,Census.sign]
    rcases (t j _).mp e with rfl|rfl
    · simp [chi,Census.sign]
    simp [chi,tags.2.2,Census.sign]

theorem upper (v : AlgebraicIndependent ℚ d) (h : Test d S) :
    Census32.U d ≤ 8 := by
  by_contra! b
  let Q := (symExtra d).Labels 0
  have k : 9 ≤ Nat.card Q := b
  let f := (Finite.equivFin Q).symm ∘ Fin.castLE k
  have j : Function.Injective f := (Finite.equivFin Q).symm.injective.comp
    (Fin.castLE_injective k)
  let t : Fin 9 → (symExtra d).Tagged 0 := fun i => (f i).out
  let X := fun i => (t i).val.val.val.val
  refine no_nine v h X (fun i => ⟨(t i).val.val.val.property.1,
    (t i).val.property,?_⟩) (fun i => (t i).val.val.property) ?_
  · have a := (t i).property
    rw [zero_vadd] at a
    exact congrArg (fun x : SymReg d => x.val.val.val) a
  intro i u g a
  apply j
  have e : g +ᵥ t u = t i :=
    Subtype.ext (Subtype.ext (Subtype.ext (Subtype.ext a)))
  have q : (Quotient.mk _ (t i) : (symExtra d).Labels 0) = Quotient.mk _ (t u) :=
    Quotient.sound ⟨g,e⟩
  simpa only [t,Quotient.out_eq] using q.symm

theorem exact_U (v : AlgebraicIndependent ℚ d) (h : Test d S) : Census32.U d = 8 :=
  le_antisymm (upper v h) (FlowOrbit.eight v)

theorem census (v : AlgebraicIndependent ℚ d) (h : Test d S) :
    Nat.card (Reg d) =
      11456 + 256*Census32.V d + 128*Census32.W d + 32*Census32.Z d := by
  rw [Census32.census v,exact_U v h]

theorem connected_regular (v : AlgebraicIndependent ℚ d) (h : Test d S)
    {X : M} (j : Joint d X) (l : loose X) : Good d X := by
  obtain ⟨Y,y,w⟩ := FlowOrbit.complex_eight v
  by_contra b
  let Z : Fin 9 → M := Fin.cases X Y
  have z (i : Fin 8) : Z i.succ = Y i := by simp [Z]
  have z0 : Z 0 = X := rfl
  apply no_nine v h Z
  · intro i
    cases i using Fin.cases with
    | zero => exact j
    | succ i =>
      rw [z]
      exact ⟨(w i).1.1,(w i).2.1,(w i).2.2.1⟩
  · intro i
    cases i using Fin.cases with
    | zero => exact l
    | succ i =>
      rw [z]
      exact FlowOrbit.support_free (w i).2.2.2
  intro i r g e
  cases i using Fin.cases <;> cases r using Fin.cases
  · rfl
  · rename_i r
    rw [z0,z] at e
    exact (b (e ▸ spin_good g (w r).1)).elim
  · rename_i i
    rw [z0,z] at e
    have s := spin_good (-g) (w i).1
    rw [← e,← spin_add,neg_add_cancel,spin_zero] at s
    exact (b s).elim
  rename_i i r
  rw [z,z] at e
  have t := congrArg (fun A : M => A FlowOrbit.left FlowOrbit.left) e
  change spin g (Y r) FlowOrbit.left FlowOrbit.left = Y i FlowOrbit.left FlowOrbit.left at t
  rw [spin_entry,mul_right_comm,
    show sg g FlowOrbit.left * sg g FlowOrbit.left = 1 from Census.sign_square _,one_mul] at t
  exact congrArg Fin.succ (y t)

#print axioms no_nine
#print axioms exact_U
#print axioms census
#print axioms connected_regular

end SP03.Triple.FourSplit.AffineCeil
