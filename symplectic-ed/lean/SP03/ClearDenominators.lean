module
public import SP03.Nilpotent

/-! A largest entry clears all matrix denominators over any valuation
subring of a field. The only residue hypothesis is the unit criterion. -/
@[expose] public section
noncomputable section
namespace SP03.Pencil
open Matrix
variable {m : ℕ} {L : Type} [Field L] (A : Subring L)

def Ordered : Prop := ∀ x : L, x ∈ A ∨ x⁻¹ ∈ A
def UnitTest (ρ : A →+* ℂ) := ∀ a : A, ρ a ≠ 0 → (a.val)⁻¹ ∈ A

def dominates (y x : L) := ∃ a : A, x = a.val * y
theorem dominates_refl (x : L) : dominates A x x := ⟨1,by simp⟩
theorem dominates_trans {x y z : L} (h : dominates A z y) (g : dominates A y x) :
    dominates A z x := by
  obtain ⟨a,rfl⟩ := h
  obtain ⟨b,rfl⟩ := g
  exact ⟨b*a,by simp [mul_assoc]⟩
theorem total (ord : Ordered A) (x y : L) : dominates A y x ∨ dominates A x y := by
  by_cases hy : y = 0
  · exact .inr ⟨0,by simp [hy]⟩
  by_cases hx : x = 0
  · exact .inl ⟨0,by simp [hx]⟩
  rcases ord (x/y) with h|h
  · exact .inl ⟨⟨x/y,h⟩,(div_mul_cancel₀ _ hy).symm⟩
  rw [inv_div] at h
  exact .inr ⟨⟨y/x,h⟩,(div_mul_cancel₀ _ hx).symm⟩

theorem largest {ι : Type} [Fintype ι] (ord : Ordered A) (x : ι → L) (i₀ : ι) :
    ∃ j, ∀ i, dominates A (x j) (x i) := by
  classical
  have aux (s : Finset ι) : ∃ j, ∀ i ∈ s, dominates A (x j) (x i) := by
    induction s using Finset.induction_on with
    | empty => exact ⟨i₀,by simp⟩
    | @insert i s _ ih =>
      obtain ⟨j,h⟩ := ih
      rcases total A ord (x i) (x j) with ij|ji
      · exact ⟨j,by simpa using And.intro ij h⟩
      · refine ⟨i,?_⟩
        intro k hk
        rcases Finset.mem_insert.mp hk with rfl|hk
        · exact dominates_refl _ _
        · exact dominates_trans A ji (h _ hk)
  simpa using aux Finset.univ

theorem clear_pole (ord : Ordered A) {ρ : A →+* ℂ} (unit : UnitTest A ρ)
    {X : Mat m L} {i j} (pole : X i j ∉ A) :
    ∃ (t : A) (Y : Mat m A), ρ t = 0 ∧ Y.map A.subtype = t.val • X ∧ Y.map ρ ≠ 0 := by
  obtain ⟨⟨a,b⟩,h⟩ := largest A ord (fun i : Entry m => X i.1 i.2) (i,j)
  have bad : X a b ∉ A := by
    intro z
    obtain ⟨c,eq⟩ := h (i,j)
    exact pole (eq.symm ▸ A.mul_mem c.property z)
  have nz : X a b ≠ 0 := fun e => bad (e.symm ▸ A.zero_mem)
  let t : A := ⟨(X a b)⁻¹,(ord _).resolve_left bad⟩
  have rt : ρ t = 0 := by
    by_contra ne
    have q : ((X a b)⁻¹)⁻¹ ∈ A := unit t ne
    exact bad (by simpa using q)
  choose y hy using h
  let Y := Matrix.of fun k l => y (k,l)
  have eq : Y.map A.subtype = t.val • X := by
    ext k l
    change (y (k,l)).val = (X a b)⁻¹ * X k l
    conv => rhs; arg 2; rw [show X k l = _ from hy (k,l)]
    rw [mul_comm _ (X (a,b).1 (a,b).2)]
    exact (inv_mul_cancel_left₀ nz _).symm
  refine ⟨t,Y,rt,eq,?_⟩
  have o : Y a b = 1 := by
    apply Subtype.ext
    exact (show (Y a b).val = (X a b)⁻¹ * X a b from congrArg (fun M => M a b) eq).trans
      (inv_mul_cancel₀ nz)
  intro z
  have v : ρ (Y a b) = 0 := congrArg (fun M : ComplexMat m => M a b) z
  rw [o,map_one] at v
  exact one_ne_zero v

end SP03.Pencil
end
