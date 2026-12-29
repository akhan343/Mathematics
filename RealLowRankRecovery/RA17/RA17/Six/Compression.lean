module

public import RA17.Clifford
public import TauCeti.LinearAlgebra.Matrix.Rank.Closed
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.Tactic

/-!
# Compressing a nonsingular design to an arbitrary pencil

For k parameters, a design of order N with N ≥ dk realizes any d-by-d
linear pencil by fixed left and right maps. A maximal rank perturbation
argument supplies the simultaneous independent columns.
-/

@[expose] public section
noncomputable section
namespace RA17.Reflection
open Matrix Module Filter Topology
variable {ι E : Type} [Fintype ι] [AddCommGroup E] [Module ℝ E]
variable {N d k : ℕ}

abbrev V (n : ℕ) := Fin n → ℝ

/-- A maximal rank matrix in a real linear family maps the kernel of itself
into its image under any variation. Append a column before passing to the limit. -/
lemma maximum_image {A B : Matrix (Fin N) ι ℝ} (h : ∀ t : ℝ, (A + t • B).rank ≤ A.rank)
    {x : ι → ℝ} (hx : A *ᵥ x = 0) : B *ᵥ x ∈ A.mulVecLin.range := by
  classical
  let Y : Matrix (Fin N) Unit ℝ := Matrix.replicateCol Unit (B *ᵥ x)
  let F (t : ℝ) := fromCols (A + t • B) Y
  have hc : Continuous F := by
    apply continuous_matrix
    intro i j
    cases j <;> simp [F] <;> fun_prop
  have hm : ∀ᶠ t in 𝓝[≠] (0:ℝ), (F t).rank ≤ A.rank := by
    filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ 0)
    let Z := Matrix.replicateCol Unit (t⁻¹ • x)
    have he : (A + t • B) * Z = Y := by
      have he' : (A + t • B) *ᵥ (t⁻¹ • x) = B *ᵥ x := by
        rw [mulVec_smul,add_mulVec,hx,zero_add,smul_mulVec,inv_smul_smul₀ ht]
      ext i j
      exact congrFun he' i
    have hf : F t = (A + t • B) * (fromCols 1 Z) := by
      rw [mul_fromCols,he,Matrix.mul_one]
    rw [hf]
    exact (rank_mul_le_left _ _).trans (h t)
  have h0 : (F 0).rank ≤ A.rank :=
    (Matrix.isClosed_setOfPred_rank_le A.rank).mem_of_tendsto
      (hc.continuousWithinAt (s := {0}ᶜ) (x := 0)).tendsto hm
  simp only [F,zero_smul,add_zero] at h0
  have hle : A.mulVecLin.range ≤ (fromCols A Y).mulVecLin.range := by
    rw [range_mulVecLin,range_mulVecLin]
    exact Submodule.span_mono (by rintro _ ⟨i,rfl⟩; exact ⟨.inl i,rfl⟩)
  have he := Submodule.eq_of_le_of_finrank_le hle (by rwa [finrank_range_mulVecLin,
    finrank_range_mulVecLin])
  rw [he,range_mulVecLin]
  exact Submodule.subset_span (show B *ᵥ x ∈ Set.range (fromCols A Y).col from ⟨.inr (),rfl⟩)

/-- Transitive evaluation and sufficiently many rows force full column rank. -/
lemma full_columns (L : E →ₗ[ℝ] Matrix (Fin N) ι ℝ) (hn : Fintype.card ι ≤ N)
    (hs : ∀ x : ι → ℝ, x ≠ 0 → ∀ y : V N, ∃ b, (L b) *ᵥ x = y) :
    ∃ a, Function.Injective (L a).mulVecLin := by
  let S := Set.range fun a => (L a).rank
  have hb : BddAbove S := ⟨N,by
    rintro _ ⟨a,rfl⟩
    simpa using (L a).rank_le_card_height⟩
  obtain ⟨m,⟨a,rfl⟩,hm⟩ := hb.exists_isGreatest_of_nonempty (Set.range_nonempty _)
  refine ⟨a,(injective_iff_map_eq_zero _).mpr fun x hx => ?_⟩
  by_contra hx'
  have hy : Function.Surjective (L a).mulVec := by
    intro y
    obtain ⟨b,rfl⟩ := hs x hx' y
    refine maximum_image (A := L a) (B := L b) (fun t => ?_) hx
    exact hm ⟨a+t • b,by simp⟩
  have hr := mulVec_surjective_iff_rank_eq_card.mp hy
  rw [Fintype.card_fin] at hr
  have hcol : Function.Injective (L a).mulVec :=
    (rank_eq_card_iff_mulVec_injective _).mp
      (le_antisymm (L a).rank_le_card_width (hr.symm ▸ hn))
  exact hx' (hcol (hx.trans (mulVec_zero _).symm))

abbrev Pencil (k d : ℕ) := V k →ₗ[ℝ] Mat d
abbrev Frame (N d : ℕ) := Fin d → V N

def table (D : Pencil k N) :
    Frame N d →ₗ[ℝ] Matrix (Fin N) (Fin d × Fin k) ℝ where
  toFun g := LinearMap.toMatrix' {
    toFun := fun u => ∑ j, (D (fun i => u (j,i))) *ᵥ g j
    map_add' := by
      intro u v
      have h (j : Fin d) : (fun i : Fin k => (u+v) (j,i)) =
          (fun i => u (j,i)) + fun i => v (j,i) := rfl
      simp only [h,map_add,add_mulVec,Finset.sum_add_distrib]
    map_smul' := by
      intro a u
      have h (j : Fin d) : (fun i : Fin k => (a • u) (j,i)) = a • fun i => u (j,i) := rfl
      simp only [h,map_smul,smul_mulVec,Finset.smul_sum,RingHom.id_apply]
  }
  map_add' := by
    intro g h
    rw [← map_add]
    congr 1
    apply LinearMap.ext
    intro u
    simp [mulVec_add,Finset.sum_add_distrib]
  map_smul' := by
    intro a g
    rw [RingHom.id_apply, ← map_smul]
    congr 1
    apply LinearMap.ext
    intro u
    simp [mulVec_smul,Finset.smul_sum]

lemma table_apply (D : Pencil k N) (g : Frame N d) (u : Fin d × Fin k → ℝ) :
    table D g *ᵥ u = ∑ j, D (fun i => u (j,i)) *ᵥ g j := by
  simp [table,LinearMap.toMatrix'_mulVec]

lemma table_full (D : Clifford.Design k N) (hn : d*k ≤ N) :
    ∃ g : Frame N d, Function.Injective (table D.pencil g).mulVecLin := by
  apply full_columns _ (by simpa)
  intro u hu y
  obtain ⟨j,i,he⟩ : ∃ j i, u (j,i) ≠ 0 := by
    by_contra! h
    exact hu (funext fun ⟨j,i⟩ => h j i)
  have hne : (fun i => u (j,i)) ≠ 0 := fun h => he (congrFun h i)
  have hs := mulVec_surjective_iff_rank_eq_card.mpr
    ((D.rank _ hne).trans (Fintype.card_fin N).symm)
  obtain ⟨v,hv⟩ := hs y
  refine ⟨Pi.single j v, ?_⟩
  rw [table_apply, Finset.sum_eq_single j]
  · simpa using hv
  · intro l _ hl
    rw [Pi.single_eq_of_ne hl,mulVec_zero]
  · simp


def columns (g : Frame N d) : V d →ₗ[ℝ] V N where
  toFun v := ∑ j, v j • g j
  map_add' := by intro v w; simp [add_smul,Finset.sum_add_distrib]
  map_smul' := by intro a v; simp [smul_smul,Finset.smul_sum]

def tensor (v : V d) (x : V k) : Fin d × Fin k → ℝ := fun ji => v ji.1 * x ji.2

theorem table_tensor (D : Pencil k N) (g : Frame N d) (v : V d) (x : V k) :
    (table D g).mulVecLin (tensor v x) = D x *ᵥ columns g v := by
  rw [mulVecLin_apply,table_apply]
  have hs (j : Fin d) : (fun i : Fin k => tensor v x (j,i)) = v j • x := rfl
  simp only [hs,columns,LinearMap.coe_mk,AddHom.coe_mk,map_smul,
    smul_mulVec,mulVec_sum,mulVec_smul]

lemma standard_columns (v : V d) : columns (fun j => Pi.single j 1) v = v := by
  ext i
  simp [columns,Finset.sum_apply, Pi.single_apply]

/-- A large enough orthogonal design compresses to any given pencil on the
same parameter space, with the right-hand map injective. -/
theorem compression (D : Clifford.Design k N) (P : Pencil k d)
    (hk : 0 < k) (hn : d*k ≤ N) :
    ∃ (G : V d →ₗ[ℝ] V N) (Q : V N →ₗ[ℝ] V d), Function.Injective G ∧
      ∀ x v, Q (D.pencil x *ᵥ G v) = P x *ᵥ v := by
  obtain ⟨g,hg⟩ := table_full D hn
  obtain ⟨R,hR⟩ := LinearMap.exists_leftInverse_of_injective _
    (LinearMap.ker_eq_bot.mpr hg)
  let T := (table P (fun j => Pi.single j 1)).mulVecLin
  refine ⟨columns g,T.comp R,?_,?_⟩
  · apply (injective_iff_map_eq_zero _).mpr
    intro v hv
    let x : V k := fun _ => 1
    have he : tensor v x = 0 := by
      apply hg
      rw [table_tensor, hv,mulVec_zero,map_zero]
    funext j
    simpa [tensor,x] using congrFun he (j,⟨0,hk⟩)
  · intro x v
    rw [LinearMap.comp_apply, ← table_tensor, ← LinearMap.comp_apply R,hR,LinearMap.id_apply]
    unfold T
    rw [table_tensor,standard_columns]

#print axioms maximum_image
#print axioms table_full
#print axioms compression
end RA17.Reflection
