module
public import FR11.FanRectangle

/-!
# Subspace rank constraints

For a symmetric nonsingular real bilinear map the span of the outputs
on V × U must have dimension at least 2r+2, whenever U ≤ V have dimensions
at least r+1 and r+2 respectively, with r a positive power of two.
-/
@[expose] public section
noncomputable section
namespace FR11.Fan
open Module Matrix

variable {d m r t : ℕ}

def outputs (A : Family ℝ d m) (x y : Vec d) : Vec m :=
  fun j => x ⬝ᵥ (A j *ᵥ y)

/-- Linear coordinates compatible with two nested subspaces. -/
theorem nested {U V : Submodule ℝ (Vec d)} (hs : U ≤ V)
    (hu : r+1 ≤ finrank ℝ U) (hv : r+2 ≤ finrank ℝ V) :
    ∃ f : Vec (r+2) →ₗ[ℝ] Vec d, Function.Injective f ∧ (∀ x, f x ∈ V) ∧
      ∀ x, (∀ j : Fin (r+2), r < j.val → x j = 0) → f x ∈ U := by
  by_cases h : U = V
  · subst V
    have hdim : finrank ℝ (Vec (r+2)) ≤ finrank ℝ U := by simpa [Vec] using hv
    obtain ⟨j,hj⟩ := finrank_le_iff_exists_linearMap.mp hdim
    exact ⟨U.subtype.comp j,Subtype.val_injective.comp hj,
      fun x => (j x).property,fun x _ => (j x).property⟩
  have hex : ∃ w ∈ V, w ∉ U := by
    by_contra! hn
    exact h (le_antisymm hs (fun _ hw => hn _ hw))
  obtain ⟨w,hw,hn⟩ := hex
  have hdim : finrank ℝ (Vec (r+1)) ≤ finrank ℝ U := by simpa [Vec] using hu
  obtain ⟨j,hj⟩ := finrank_le_iff_exists_linearMap.mp hdim
  let trunc : Vec (r+2) →ₗ[ℝ] Vec (r+1) := LinearMap.pi fun i => LinearMap.proj i.castSucc
  let last : Vec (r+2) →ₗ[ℝ] ℝ := LinearMap.proj (Fin.last (r+1))
  let f := U.subtype.comp (j.comp trunc) + last.smulRight w
  have he (x : Vec (r+2)) : f x = (j (trunc x)).val + last x • w := rfl
  refine ⟨f,?_,fun x => ?_,fun x hx => ?_⟩
  · rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    intro x hx
    rw [he] at hx
    have hl : last x = 0 := by
      by_contra hne
      apply hn
      apply (U.smul_mem_iff hne).mp
      rw [eq_neg_of_add_eq_zero_right hx]
      exact U.neg_mem (j (trunc x)).property
    rw [hl,zero_smul,add_zero] at hx
    have ht : trunc x = 0 := hj ((Subtype.ext hx).trans (map_zero j).symm)
    funext i
    cases i using Fin.lastCases with
    | last => exact hl
    | cast j => exact congrFun ht j
  · rw [he]
    exact V.add_mem (hs (j (trunc x)).property) (V.smul_mem _ hw)
  · rw [he,show last x = 0 from hx (Fin.last _) (by simp),zero_smul,add_zero]
    exact (j _).property

theorem subspace_bound {A : Family ℝ d m} (hA : ∀ j, (A j).IsHermitian) (h : Retrieves A)
    {U V : Submodule ℝ (Vec d)} (hs : U ≤ V)
    (hu : r+1 ≤ finrank ℝ U) (hv : r+2 ≤ finrank ℝ V)
    {S : Submodule ℝ (Vec m)} (ht : ∀ x ∈ V, ∀ y ∈ U, outputs A x y ∈ S)
    (e : ℕ) (hr : r = 2^(e+1)) : 2*r+2 ≤ finrank ℝ S := by
  obtain ⟨f,hf,h₁,h₂⟩ := nested hs hu hv
  let k := finrank ℝ S
  have hdim : finrank ℝ S ≤ finrank ℝ (Vec k) := by simp [Vec,k]
  obtain ⟨j,hj⟩ := finrank_le_iff_exists_linearMap.mp hdim
  obtain ⟨g,hg⟩ := LinearMap.exists_extend j
  have hzero (z : Vec m) (hz : z ∈ S) (hgz : g z = 0) : z = 0 := by
    let u : S := ⟨z,hz⟩
    have hu : j u = 0 := by rw [← hg]; exact hgz
    exact congrArg Subtype.val (hj (hu.trans (map_zero j).symm))
  let B := fromFamily A hA h
  let F : Rectangle (r+2) r k :=
    { F := fun p => g (B.F (f p.1,f p.2))
      cont := g.continuous_of_finiteDimensional.comp (B.cont.comp
        ((f.continuous_of_finiteDimensional.comp continuous_fst).prodMk
          (f.continuous_of_finiteDimensional.comp continuous_snd)))
      swap := fun x y => by rw [B.swap]
      neg := fun x y => by rw [map_neg,B.neg,map_neg]
      regular := fun x y hx hy hy' hz =>
        B.regular _ _ (fun a => hx (hf (a.trans (map_zero f).symm)))
          (fun a => hy (hf (a.trans (map_zero f).symm)))
          (hzero _ (ht _ (h₁ x) _ (h₂ _ hy')) hz) }
  exact F.lower e hr (by omega)

/-- The span of outputs on the indicated rectangle. -/
def rectangleSpan (A : Family ℝ d m) (V U : Submodule ℝ (Vec d)) : Submodule ℝ (Vec m) :=
  Submodule.span ℝ {z | ∃ x ∈ V, ∃ y ∈ U, z = outputs A x y}

theorem rectangle_rank {A : Family ℝ d m} (hA : ∀ j, (A j).IsHermitian) (h : Retrieves A)
    {U V : Submodule ℝ (Vec d)} (hs : U ≤ V)
    (hu : r+1 ≤ finrank ℝ U) (hv : r+2 ≤ finrank ℝ V)
    (e : ℕ) (hr : r = 2^(e+1)) : 2*r+2 ≤ finrank ℝ (rectangleSpan A V U) :=
  subspace_bound hA h hs hu hv
    (fun x hx y hy => Submodule.subset_span ⟨x,hx,y,hy,rfl⟩) e hr

theorem combinations_bound {A : Family ℝ d m} (hA : ∀ j, (A j).IsHermitian) (h : Retrieves A)
    {U V : Submodule ℝ (Vec d)} (hs : U ≤ V)
    (hu : r+1 ≤ finrank ℝ U) (hv : r+2 ≤ finrank ℝ V)
    (T : Vec m →ₗ[ℝ] Vec t) (hT : Function.Surjective T)
    (ht : ∀ x ∈ V, ∀ y ∈ U, T (outputs A x y) = 0)
    (e : ℕ) (hr : r = 2^(e+1)) : 2*r+2+t ≤ m := by
  have hb := subspace_bound hA h hs hu hv (S := T.ker) (fun x hx y hy => ht x hx y hy) e hr
  have he := T.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hT,finrank_top] at he
  rw [show finrank ℝ (Vec m) = m by simp [Vec],show finrank ℝ (Vec t) = t by simp [Vec]] at he
  exact (Nat.add_le_add_right hb t).trans_eq ((Nat.add_comm _ _).trans he)

/-- The independent output combinations vanish whenever their second input
lies in a common subspace of the stated dimension. -/
def CommonKernel (A : Family ℝ d m) (u t : ℕ) : Prop :=
  ∃ U : Submodule ℝ (Vec d), u ≤ finrank ℝ U ∧
  ∃ T : Vec m →ₗ[ℝ] Vec t, Function.Surjective T ∧
    ∀ x, ∀ y ∈ U, T (outputs A x y) = 0

theorem common_kernel_bound {A : Family ℝ d m} (hA : ∀ j, (A j).IsHermitian)
    (h : Retrieves A) (hd : r+2 ≤ d) (hc : CommonKernel A (r+1) t)
    (e : ℕ) (hr : r = 2^(e+1)) : 2*r+2+t ≤ m := by
  obtain ⟨U,hu,T,hT,ht⟩ := hc
  exact combinations_bound hA h le_top hu (by simpa [Vec] using hd) T hT
    (fun x _ => ht x) e hr

#print axioms rectangle_rank
#print axioms combinations_bound
#print axioms common_kernel_bound

end FR11.Fan
