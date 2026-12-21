module
public import SP03.Macaulay

/-! Transfer injectivity of a rectangular matrix from a residue field
by lifting a left inverse. Discarding rows is unnecessary. -/
@[expose] public section
noncomputable section
namespace SP03.Projective
open Matrix Module
variable {R K I ρ τ : Type} [CommRing R] [Field K] [Fintype ρ] [Fintype τ]

theorem left_matrix [DecidableEq τ] {A : Matrix ρ τ K} (inj : Function.Injective A.mulVec) :
    ∃ B : Matrix τ ρ K, B*A = 1 := by
  classical
  obtain ⟨g,hg⟩ := A.mulVecLin.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr inj)
  refine ⟨LinearMap.toMatrix' g, Matrix.mulVec_injective ?_⟩
  funext x
  rw [← mulVec_mulVec, LinearMap.toMatrix'_mulVec,one_mulVec]
  exact DFunLike.congr_fun hg x

theorem lift_injective (φ : R →+* ℂ) (inj : Function.Injective φ)
    (ψ : R →+* K) (sur : Function.Surjective ψ)
    (A : Matrix ρ τ R) (test : Function.Injective (A.map ψ).mulVec) :
    Function.Injective (A.map φ).mulVec := by
  classical
  obtain ⟨B,hB⟩ := left_matrix test
  choose b hb using fun i j => sur (B i j)
  let C := Matrix.of b
  have eq : C.map ψ = B := Matrix.ext hb
  have hn : ((C*A).map ψ).det ≠ 0 := by rw [Matrix.map_mul,eq,hB,det_one]; exact one_ne_zero
  have ne := lift_minor φ inj ψ _ hn
  rw [Matrix.map_mul] at ne
  have a := Matrix.mulVec_injective_of_isUnit
    ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr ne))
  intro x y e
  apply a
  rw [← mulVec_mulVec,← mulVec_mulVec,e]

def stack {κ : Type} (A : Matrix ρ τ R) (B : Matrix κ τ R) : Matrix (ρ ⊕ κ) τ R :=
  Matrix.of fun i j => Sum.elim (fun a => A a j) (fun b => B b j) i

def selection {κ : Type} [DecidableEq τ] (f : κ → τ) : Matrix κ τ R :=
  Matrix.of fun i j => if f i = j then 1 else 0

theorem pull_rows (W : Submodule ℂ (I → ℂ)) (v : τ → I → ℂ) (A : Matrix ρ τ ℂ)
    (inj : Function.Injective A.mulVec) (h : ∀ i, ∑ j, A i j • v j ∈ W)
    (j : τ) : v j ∈ W := by
  classical
  obtain ⟨B,hb⟩ := left_matrix inj
  have t := W.sum_mem (t:=Finset.univ) (fun i _ => W.smul_mem (B j i) (h i))
  simp only [Finset.smul_sum,smul_smul] at t
  rw [Finset.sum_comm] at t
  simp only [← Finset.sum_smul,← Matrix.mul_apply,hb] at t
  simpa [Matrix.one_apply] using t

theorem selected_bound [Fintype I] [DecidableEq τ] {k : ℕ}
    (v : τ → I → ℂ) (A : Matrix ρ τ R) (φ : R →+* ℂ) (f : Fin k → τ)
    (rel : ∀ i, ∑ j, φ (A i j) • v j = 0)
    (inj : Function.Injective ((stack A (selection f)).map φ).mulVec) :
    finrank ℂ (evaluation v).range ≤ k := by
  let W := (evaluation (v ∘ f)).range
  have mem (j) : v j ∈ W := by
    apply pull_rows W v _ inj _ j
    rintro (i|i)
    · exact (rel i).symm ▸ W.zero_mem
    · simpa [W,stack,selection,apply_ite φ] using mem_evaluation (v ∘ f) i
  have sub : (evaluation v).range ≤ W := by
    rintro _ ⟨c,rfl⟩
    exact W.sum_mem fun j _ => W.smul_mem (c j) (mem j)
  have b := (Submodule.finrank_mono sub).trans
    (LinearMap.finrank_range_le (evaluation (v ∘ f)))
  simpa using b

end SP03.Projective
end
