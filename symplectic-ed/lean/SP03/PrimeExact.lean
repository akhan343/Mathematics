module
public import SP03.PrimeBoundary

/-! The full specialization test, including the upper bound. No assumption
about the unknown number of characteristic-zero roots enters the test. -/
@[expose] public section
noncomputable section
namespace SP03.PrimeFiber
open Matrix PrimeLift
variable {m p : ℕ} [Fact p.Prime]


variable {u : Mat m (k p)}

def Regular {R : Type} [CommRing R] (u : Mat m R) :=
  ∀ X, eqs u X = 0 → (jac u X).det ≠ 0

theorem reduction_equiv (U : Mat m (O p)) (free : Clear ((red p).mapMatrix U))
    (simple : Regular ((red p).mapMatrix U)) :
    Nonempty (Roots ((inc p).mapMatrix U) ≃ Roots ((red p).mapMatrix U)) := by
  let i : Roots U → Roots ((inc p).mapMatrix U) :=
    fun x => ⟨(inc p).mapMatrix x.val, by rw [← eqs_map,x.property,map_zero]⟩
  let r : Roots U → Roots ((red p).mapMatrix U) :=
    fun x => ⟨(red p).mapMatrix x.val, by rw [← eqs_map,x.property,map_zero]⟩
  have inj : Function.Injective (inc p) := Subtype.val_injective
  have b : Function.Bijective i := by
    refine ⟨fun _ _ e => Subtype.ext (Matrix.map_injective inj (congrArg Subtype.val e)),?_⟩
    rintro ⟨X,h⟩
    obtain ⟨A,rfl⟩ := no_escape free h
    rw [← eqs_map] at h
    exact ⟨⟨A,Matrix.map_injective inj (h.trans (map_zero (inc p).mapMatrix).symm)⟩,rfl⟩
  have t : Function.Bijective r := by
    constructor
    · intro a b e
      exact Subtype.ext (unique b.property a.property (congrArg Subtype.val e)
        (simple _ (r b).property))
    · rintro ⟨X,h⟩
      obtain ⟨A,⟨w,z⟩,_⟩ := full_lift (U:=U) (X:=X) ⟨h,simple _ h⟩
      exact ⟨⟨A,z⟩,Subtype.ext w⟩
  exact ⟨(Equiv.ofBijective i b).symm.trans (Equiv.ofBijective r t)⟩

theorem good_reduction (free : Clear u) (simple : Regular u) :
    Nonempty (Roots u ≃ Fin (edDegree m)) := by
  obtain ⟨U,rfl,⟨w⟩⟩ := generic_lift u
  obtain ⟨f⟩ := reduction_equiv U free simple
  exact ⟨f.symm.trans w⟩

theorem exact_count {d : ℕ} (free : Clear u) (simple : Regular u)
    (n : Nonempty (Roots u ≃ Fin d)) : GenericCount m d := by
  obtain ⟨e⟩ := good_reduction free simple
  obtain ⟨f⟩ := n
  exact generic_iff_degree.mpr (Fin.equiv_iff_eq.mp ⟨e.symm.trans f⟩)

theorem upper {d : ℕ} (free : Clear u) (simple : Regular u) (f : Roots u → Fin d)
    (i : Function.Injective f) : edDegree m ≤ d := by
  obtain ⟨e⟩ := good_reduction free simple
  simpa using Fintype.card_le_of_injective _ (i.comp e.symm.injective)

theorem rank_four {v : Mat 4 (k p)} (free : Clear v) (simple : Regular v)
    (n : Nonempty (Roots v ≃ Fin 31392)) :
    GenericCount 4 31392 ∧ ¬ (∀ m, 1 ≤ m → GenericCount m (prediction m)) := by
  have e := exact_count free simple n
  exact ⟨e,incompatible e⟩

end SP03.PrimeFiber
