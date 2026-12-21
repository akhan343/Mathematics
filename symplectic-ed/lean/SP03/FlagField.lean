module
public import SP03.FlagMeasure

/-! The infinitesimal diagonal action on the extension Grassmannians. Its zero subspaces are exactly the invariant coordinate subspaces. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Flags
open Matrix Pencil
variable {m n : ℕ} {U Z : ComplexMat m}

open Module
def weight : Idx n → ℂ
  | .inl i => ((i.val+1:ℕ):ℂ)
  | .inr i => -((i.val+1:ℕ):ℂ)

theorem weight_swap (i : Idx n) : weight i.swap = -weight i := by
  cases i <;> simp [weight]

theorem weight_inj : Function.Injective (weight (n:=n)) := by
  rintro (i|i) (j|j) h
  · simp only [weight] at h
    have e : i.val + 1 = j.val + 1 := by exact_mod_cast h
    simp [Fin.ext (Nat.add_right_cancel e)]
  · have e : (((i.val+1)+(j.val+1):ℕ):ℂ) = 0 := by
      rw [Nat.cast_add,show ((i.val+1:ℕ):ℂ) = -((j.val+1:ℕ):ℂ) from h,neg_add_cancel]
    have : i.val+1+(j.val+1)=0 := by exact_mod_cast e
    omega
  · have e : (((j.val+1)+(i.val+1):ℕ):ℂ) = 0 := by
      rw [Nat.cast_add,show ((j.val+1:ℕ):ℂ) = -((i.val+1:ℕ):ℂ) from h.symm,neg_add_cancel]
    have : j.val+1+(i.val+1)=0 := by exact_mod_cast e
    omega
  · simp only [weight,neg_inj] at h
    have e : i.val + 1 = j.val + 1 := by exact_mod_cast h
    simp [Fin.ext (Nat.add_right_cancel e)]

abbrev EndSpace (n : ℕ) := Module.End ℂ (Space n)

def diagField (n : ℕ) : EndSpace n where
  toFun x := fun i => weight i * x i
  map_add' x y := by ext i; simp [mul_add]
  map_smul' c x := by ext i; simp; ring

@[simp] theorem diag_apply (x : Space n) (i : Idx n) :
    diagField n x i=weight i*x i := rfl

def preserves (P : Plane n) (D : EndSpace n) := ∀ x ∈ P, D x ∈ P

theorem project_axis {P : Plane n} (h : preserves P (diagField n))
    {x : Space n} (u : x ∈ P) {i : Idx n} (e : x i ≠ 0) :
    Pi.single i (1:ℂ) ∈ P := by
  have separate (s : Finset (Idx n)) :
      ∃ y ∈ P, y i ≠ 0 ∧ ∀ j ∈ s, j ≠ i → y j = 0 := by
    induction s using Finset.induction_on with
    | empty => exact ⟨x,u,e,by simp⟩
    | @insert j s _ ih =>
      obtain ⟨y,a,b,c⟩ := ih
      by_cases r : j=i
      · subst j
        exact ⟨y,a,b,by simpa using c⟩
      refine ⟨_,P.sub_mem (h y a) (P.smul_mem (weight j) a),?_,?_⟩
      · simp only [Pi.sub_apply,diag_apply,Pi.smul_apply,smul_eq_mul,← sub_mul]
        exact mul_ne_zero (sub_ne_zero.mpr (weight_inj.ne (Ne.symm r))) b
      · intro k hk q
        rcases Finset.mem_insert.mp hk with rfl|z
        · simp
        · simp [c k z q]
  obtain ⟨y,a,b,c⟩ := separate Finset.univ
  have eq : (y i)⁻¹ • y = Pi.single i (1:ℂ) := by
    ext j
    by_cases g : j=i
    · subst j; simp [b]
    · simp [g,c j (Finset.mem_univ _) g]
  rw [← eq];exact P.smul_mem _ a

theorem from_axes {P : Plane n} {V : Space n →ₗ[ℂ] Space n}
    (h : ∀ i, Pi.single i (1:ℂ) ∈ P → V (Pi.single i 1) ∈ P)
    (a : ∀ x ∈ P, ∀ i, x i ≠ 0 → Pi.single i (1:ℂ) ∈ P) : preserves P V := by
  intro x e
  have k : x = ∑ i : Idx n, x i • Pi.single i (1:ℂ) := by
    ext j; simp [Finset.sum_apply,Pi.single_apply]
  rw [k,map_sum]
  apply P.sum_mem
  intro i _
  by_cases u : x i = 0
  · simp [u]
  · rw [map_smul]; exact P.smul_mem _ (h _ (a _ e _ u))

theorem diag_iff (P : Plane n) : preserves P (diagField n) ↔ stable P := by
  constructor
  · intro a z _ v hv
    have k : (fun i => z i*v i) = ∑ i : Idx n, (z i*v i) • Pi.single i (1:ℂ) := by
      ext j; simp [Finset.sum_apply,Pi.single_apply]
    rw [k]
    apply P.sum_mem
    intro i _
    by_cases u : v i = 0
    · simp [u]
    · exact P.smul_mem _ (project_axis a hv u)
  · intro h x hx
    rw [← coord_support h] at hx ⊢
    intro i hi
    rw [diag_apply,hx i hi,mul_zero]

end SP03.Series.Flags
end
