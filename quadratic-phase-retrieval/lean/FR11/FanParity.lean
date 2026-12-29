module
public import FR11.FanRank

/-!
# Parity on a signal subspace and a cross term

The output operator need not be an involution on its full domain.
Only its prescribed actions on the two groups of products matter.
-/
@[expose] public section
noncomputable section
namespace FR11.Fan
open Module Matrix
variable {d m n : ℕ}

theorem restriction_rank {A : Family ℝ d m} (hA : ∀ j, (A j).IsHermitian) (h : Retrieves A)
    {U : Submodule ℝ (Vec d)} (hu : n ≤ finrank ℝ U) {S : Submodule ℝ (Vec m)}
    (ht : ∀ x ∈ U, ∀ y ∈ U, outputs A x y ∈ S) : minimum ℝ n ≤ finrank ℝ S := by
  have hd : finrank ℝ (Vec n) ≤ finrank ℝ U := by simpa [Vec] using hu
  obtain ⟨f,hf⟩ := finrank_le_iff_exists_linearMap.mp hd
  let L := U.subtype.comp f
  have hL : Function.Injective L := Subtype.val_injective.comp hf
  let k := finrank ℝ S
  have hdim : finrank ℝ S ≤ finrank ℝ (Vec k) := by simp [Vec,k]
  obtain ⟨j,hj⟩ := finrank_le_iff_exists_linearMap.mp hdim
  obtain ⟨g,hg⟩ := LinearMap.exists_extend j
  have hzero (z : Vec m) (hz : z ∈ S) (hgz : g z = 0) : z = 0 := by
    let u : S := ⟨z,hz⟩
    have hu : j u = 0 := by rw [← hg]; exact hgz
    exact congrArg Subtype.val (hj (hu.trans (map_zero j).symm))
  let B (x y : Vec n) := g (outputs A (L x) (L y))
  have hs : ∀ x y, B x y = B y x :=
    fun _ _ => congrArg g (funext fun i => bilinear_symm (hA i) _ _)
  apply minimum_le
  refine ⟨_,matrices_hermitian hs,?_⟩
  apply matrices_retrieves hs
  · intro x y z
    unfold B
    rw [map_add L,← map_add g]
    apply congrArg g; funext i; exact add_dotProduct _ _ _
  · intro a x y
    unfold B
    rw [map_smul L,← map_smul g]
    apply congrArg g; funext i; exact smul_dotProduct _ _ _
  · intro x y hxy
    have hz := hzero _ (ht _ (f x).property _ (f y).property) hxy
    have hv := (retrieves_iff_nonsingular hA).mp h (L x) (L y) (fun i => congrFun hz i)
    exact hv.imp (fun he => hL (he.trans (map_zero L).symm))
      (fun he => hL (he.trans (map_zero L).symm))

theorem cross_rank {A : Family ℝ d m} (hA : ∀ j, (A j).IsHermitian) (h : Retrieves A)
    {U : Submodule ℝ (Vec d)} {z : Vec d} (hz : z ≠ 0) {S : Submodule ℝ (Vec m)}
    (ht : ∀ x ∈ U, outputs A x z ∈ S) : finrank ℝ U ≤ finrank ℝ S := by
  let L : Vec d →ₗ[ℝ] Vec m :=
    { toFun := fun x => outputs A x z
      map_add' := fun _ _ => funext fun _ => add_dotProduct _ _ _
      map_smul' := fun _ _ => funext fun _ => smul_dotProduct _ _ _ }
  let f := (L.comp U.subtype).codRestrict S (fun x => ht x x.property)
  apply LinearMap.finrank_le_finrank_of_injective (f := f)
  rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
  intro x hx
  have he : outputs A x z = 0 := congrArg Subtype.val hx
  exact Subtype.ext (((retrieves_iff_nonsingular hA).mp h x z (fun i => congrFun he i)).resolve_right hz)

theorem parity_general (A : Family ℝ d m) (hA : ∀ j, (A j).IsHermitian) (h : Retrieves A)
    (U : Submodule ℝ (Vec d)) (hu : n ≤ finrank ℝ U) (z : Vec d) (hz : z ≠ 0)
    (E : Vec m →ₗ[ℝ] Vec m)
    (he : ∀ x ∈ U, ∀ y ∈ U, E (outputs A x y) = outputs A x y)
    (ho : ∀ x ∈ U, E (outputs A x z) = -outputs A x z) :
    minimum ℝ n + finrank ℝ U ≤ m := by
  let P := (E - LinearMap.id).ker
  let N := (E + LinearMap.id).ker
  have hp : minimum ℝ n ≤ finrank ℝ P := by
    apply restriction_rank hA h hu
    intro x hx y hy
    exact sub_eq_zero.mpr (he x hx y hy)
  have hn : finrank ℝ U ≤ finrank ℝ N := by
    apply cross_rank hA h hz
    intro x hx
    change E (outputs A x z) + outputs A x z = 0
    rw [ho x hx,neg_add_cancel]
  have dis : P ⊓ N = ⊥ := by
    apply eq_bot_iff.mpr
    intro x hx
    have he' : E x - x = 0 := hx.1
    have ho' : E x + x = 0 := hx.2
    rw [sub_eq_zero.mp he'] at ho'
    funext i
    have h' : x i + x i = 0 := congrFun ho' i
    change x i = 0
    linarith
  have heq := P.finrank_sup_add_finrank_inf_eq N
  rw [dis,finrank_bot,add_zero] at heq
  have hle := (P ⊔ N).finrank_le
  rw [show finrank ℝ (Vec m) = m by simp [Vec]] at hle
  omega

theorem parity_bound (A : Family ℝ 7 m) (hA : ∀ j, (A j).IsHermitian) (h : Retrieves A)
    (U : Submodule ℝ (Vec 7)) (hu : 6 ≤ finrank ℝ U) (z : Vec 7) (hz : z ≠ 0)
    (E : Vec m →ₗ[ℝ] Vec m)
    (he : ∀ x ∈ U, ∀ y ∈ U, E (outputs A x y) = outputs A x y)
    (ho : ∀ x ∈ U, E (outputs A x z) = -outputs A x z) : 16 ≤ m := by
  have hb := parity_general A hA h U hu z hz E he ho
  rw [exact_six] at hb
  omega

#print axioms restriction_rank
#print axioms cross_rank
#print axioms parity_general
#print axioms parity_bound

end FR11.Fan
