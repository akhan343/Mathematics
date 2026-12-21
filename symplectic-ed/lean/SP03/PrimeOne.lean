module
public import SP03.PrimeOneSimple

/-! No matrix solves the test system over the prime field. Its geometric
fiber has four simple points and gives the exact characteristic-zero count. -/
@[expose] public section
noncomputable section
namespace SP03.PrimeFiber.One
open Matrix PrimeLift RankOne
variable {K : Type} [Field K]

open Polynomial

def modulus (K : Type) [Field K] : Polynomial K := X^4-X^3-1

theorem degree : (modulus K).natDegree = 4 := by
  unfold modulus
  compute_degree!

theorem separable [CharP K 3] [IsAlgClosed K] : (modulus K).Separable := by
  rw [separable_def,isCoprime_iff_aeval_ne_zero_of_isAlgClosed K K]
  intro a
  change (modulus K).eval a ≠ 0 ∨ (derivative (modulus K)).eval a ≠ 0
  by_cases z : a=0
  · exact Or.inl (by simp [modulus,z])
  · right
    simp [modulus,three (K:=K)]
    rw [show (2:K)+1=0 by linear_combination three (K:=K),zero_mul,sub_zero]
    exact pow_ne_zero _ z

def scalar [CharP K 3] [IsAlgClosed K] : {a : K // a^4-a^3-1=0} ≃ Fin 4 := by
  classical
  have eq : (modulus K).roots.toFinset.card = 4 := by
    rw [Multiset.toFinset_card_of_nodup (nodup_roots separable),
      ← (IsAlgClosed.splits _).natDegree_eq_card_roots, degree]
  have n : modulus K ≠ 0 := ne_zero_of_natDegree_gt (show 0 < _ by rw [degree]; decide)
  refine Equiv.trans (Equiv.subtypeEquiv (Equiv.refl K) ?_) (Finset.equivFinOfCardEq eq)
  intro t
  simp only [Equiv.refl_apply,Multiset.mem_toFinset,mem_roots n,IsRoot.def]
  simp [modulus]

def coordinates [CharP K 3] : Roots (datum K) ≃ {a : K // a^4-a^3-1=0} where
  toFun x := ⟨x.val l l,(reduce_zero x.property).2⟩
  invFun a := ⟨diagonalAt a.val,produce a.property⟩
  left_inv x := Subtype.ext (reduce_zero x.property).1.symm
  right_inv a := Subtype.ext (diagonal_entries a.val).1

theorem none_rational : IsEmpty (Roots (datum (ZMod 3))) := by
  have n : ∀ a : ZMod 3, a^4-a^3-1≠0 := by decide +kernel
  exact ⟨fun x => n _ (coordinates x).property⟩

theorem geometric_four [CharP K 3] [IsAlgClosed K] :
    Nonempty (Roots (datum K) ≃ Fin 4) := ⟨coordinates.trans scalar⟩

theorem nonsplit_dimension :
    Module.finrank (ZMod 3) (AlgebraAt (datum (ZMod 3))) = 4 := by
  let := closed 3
  let := characteristic 3
  let φ := ZMod.castHom (dvd_refl 3) (k 3)
  have e : φ.mapMatrix (datum (ZMod 3))=datum (k 3) := by
    rw [datum,RingHom.mapMatrix_apply,map_single,map_one]
    rfl
  rw [base_dimension φ,e]
  exact split_dimension regular (coordinates.trans scalar)

theorem exact_rank_one : GenericCount 1 4 := by
  let := closed 3
  let := characteristic 3
  exact exact_count (p:=3) no_infinity regular geometric_four

end SP03.PrimeFiber.One
