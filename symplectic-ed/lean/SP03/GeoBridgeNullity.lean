module
public import SP03.GeoBridgeProjection

/-! The affine incidence is regular in the fixed-tensor extension space. Exact projective Hessian nullity and excess dimension for every critical tensor. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Flags.Bridge
open Matrix Gauge
variable {m r : ℕ} {U Z W : ComplexMat m} {A B : Tall m r ℂ} {K : Sq r ℂ}

variable {h : ℕ} {V T G H : Box r h} {E F P Q : Tall m r ℂ}

open Module

theorem factor_rank (p : Critical U A B K) : (matrix A B K).rank = K.rank := by
  obtain ⟨E,e⟩ := p.left
  obtain ⟨F,f⟩ := p.right
  have z : Eᵀ * matrix A B K * F=K := by
    rw [matrix,← Matrix.mul_assoc,← Matrix.mul_assoc,e,Matrix.one_mul,
      Matrix.mul_assoc,back_pair f,Matrix.mul_one]
  refine le_antisymm ((rank_mul_le_left _ _).trans (rank_mul_le_right _ _)) ?_
  have w := (rank_mul_le_left (Eᵀ * matrix A B K) F).trans (rank_mul_le_right _ _)
  rwa [z] at w

theorem image_compare {X Y Z : Type} [AddCommGroup X] [Module ℂ X] [FiniteDimensional ℂ X]
    [AddCommGroup Y] [Module ℂ Y] [AddCommGroup Z] [Module ℂ Z]
    (L : Submodule ℂ X) (π : X →ₗ[ℂ] Y) (ρ : X →ₗ[ℂ] Z)
    (k : LinearMap.ker (ρ.comp L.subtype) = LinearMap.ker (π.comp L.subtype)) :
    finrank ℂ (L.map π) = finrank ℂ (L.map ρ) := by
  have g := (π.comp L.subtype).finrank_range_add_finrank_ker
  have u := (ρ.comp L.subtype).finrank_range_add_finrank_ker
  rw [k] at u
  rw [LinearMap.range_comp,Submodule.range_subtype] at g u
  exact Nat.add_right_cancel (g.trans u.symm)

theorem dimensions (p : Critical U A B K) (e : Eᵀ*A=1) (f : Fᵀ*B=1)
    (v : KernelFrame K V G) (t : KernelFrame Kᵀ T H) :
    finrank ℂ (fiberTangent U A B K) =
      finrank ℂ (LinearMap.ker (tests (U-matrix A B K) A E B F V G T H)) := by
  let L := fixed U A B K
  let π := (trivialMotion A B K).mkQ
  let ρ := project A E B F G H
  have k : LinearMap.ker (ρ.comp L.subtype) = LinearMap.ker (π.comp L.subtype) := by
    ext x
    rw [LinearMap.ker_comp,LinearMap.ker_comp,Submodule.mem_comap,Submodule.mem_comap,
      LinearMap.mem_ker,Submodule.ker_mkQ]
    exact project_gauge e f v t (LinearMap.mem_ker.mp x.property.1)
  rw [← projected p e f v t]
  exact image_compare L π ρ k

theorem balance (a : AlgebraicIndependent ℚ (flat U)) (p : Critical U A B K)
    (j : h = r-(matrix A B K).rank) :
    4*r*h + finrank ℂ (fiberTangent U A B K) = 4*m*h + h := by
  obtain ⟨E,e⟩ := p.left
  obtain ⟨F,f⟩ := p.right
  rw [factor_rank p] at j
  obtain ⟨V,G,v⟩ := frames j
  obtain ⟨T,H,t⟩ := frames (K:=Kᵀ) (h:=h) (by rw [rank_transpose,j])
  have z := (tests (U-matrix A B K) A E B F V G T H).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (tests_onto a p e f v t),finrank_top,← dimensions p e f v t] at z
  simp only [Slice,Tests,Box,Tall,Sq,Idx,finrank_prod,finrank_matrix,finrank_pi,
    Fintype.card_fin,finrank_self,mul_one,Fintype.card_sum] at z
  have c := rank_cells h
  have b : h*(h-1)+h=h*h := by cases h <;> simp [Nat.mul_add]
  nlinarith

theorem fiber_dimension (a : AlgebraicIndependent ℚ (flat U)) (p : Critical U A B K) (b : r≤m) :
    finrank ℂ (fiberTangent U A B K) = (r-(matrix A B K).rank)*(4*(m-r)+1) := by
  have w := balance a p rfl
  have u := Nat.sub_add_cancel b
  exact Nat.add_left_cancel (w.trans (by generalize r-(matrix A B K).rank=h; nlinarith))

theorem nullity (a : AlgebraicIndependent ℚ (flat U)) (p : Critical U A B K)
    (n : matrix A B K≠0) (b : r≤m) :
    finrank ℂ (LinearMap.ker (quotientHess a p n)) =
      (r-(matrix A B K).rank)*(4*(m-r)+1) := by
  rw [clean a p n,fiber_dimension a p b]

theorem excess_dimension (a : AlgebraicIndependent ℚ (flat U)) (p : Critical U A B K)
    (n : matrix A B K≠0) (b : r≤m) :
    finrank ℂ (Module.Dual ℂ (Tangent A B K) ⧸ LinearMap.range (quotientHess a p n)) =
      (r-(matrix A B K).rank)*(4*(m-r)+1) := by
  rw [(excess a p n).finrank_eq,Subspace.dual_finrank_eq,fiber_dimension a p b]

end SP03.Series.Flags.Bridge
end
