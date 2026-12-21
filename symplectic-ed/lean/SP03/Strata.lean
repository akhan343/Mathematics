module
public import SP03.Conjugacy
public import TauCeti.LinearAlgebra.Matrix.Rank
public import TauCeti.RingTheory.HahnSeries.Map

/-! Intrinsic contributions by rank, independent of the chosen
algebraically independent complex data. -/
@[expose] public section
noncomputable section
namespace SP03.Series
open Matrix HahnSeries
variable {m : ℕ} {U V : ComplexMat m}

def extend_coeff (f : ℂ ≃+* ℂ) : F ≃+* F where
  toFun := mapRingHom f.toRingHom
  invFun := mapRingHom f.symm.toRingHom
  left_inv x := by ext q; simp
  right_inv x := by ext q; simp
  map_mul' x y := map_mul (mapRingHom f.toRingHom) x y
  map_add' x y := map_add (mapRingHom f.toRingHom) x y

@[simp] theorem coeff_extend (f : ℂ ≃+* ℂ) (x : F) (q : ℚ) :
    (extend_coeff f x).coeff q = f (x.coeff q) :=
  HahnSeries.coeff_mapRingHom f.toRingHom x q

theorem preserves_parameter (f : ℂ ≃+* ℂ) : extend_coeff f parameter = parameter := by
  ext q
  rw [coeff_extend]
  simp only [parameter,coeff_single]
  split <;> simp

theorem preserves_limit (f : ℂ ≃+* ℂ) (X : Mat m F) :
    limit ((extend_coeff f).mapMatrix X) = f.mapMatrix (limit X) := by
  ext i j
  change (parameter * extend_coeff f (X i j)).coeff 0 = f ((parameter * X i j).coeff 0)
  rw [← preserves_parameter f,← map_mul,preserves_parameter,coeff_extend]

theorem preserves_input (f : ℂ ≃+* ℂ) (e : ∀ i j, f (U i j) = V i j) :
    (extend_coeff f).mapMatrix (rescaled U) = rescaled V := by
  ext i j : 1
  change extend_coeff f (parameter⁻¹ * C (U i j)) = parameter⁻¹ * C (V i j)
  rw [map_mul,map_inv₀,preserves_parameter,← e]
  congr 1
  ext q
  rw [coeff_extend]
  change f ((HahnSeries.single (0:ℚ) (U i j)).coeff q) =
    (HahnSeries.single (0:ℚ) (f (U i j))).coeff q
  simp only [coeff_single]
  split <;> simp

theorem preserves_rank (f : ℂ ≃+* ℂ) (X : ComplexMat m) :
    (f.mapMatrix X).rank = X.rank := by
  exact X.rank_map f.toRingHom

theorem stratum_equiv (a : AlgebraicIndependent ℚ (flat U))
    (b : AlgebraicIndependent ℚ (flat V)) (r : ℕ) :
    Nonempty (Stratum U r ≃ Stratum V r) := by
  obtain ⟨f,c⟩ := conjugate a b
  have d := preserves_input (U:=U) (V:=V) f fun i j => c (i,j)
  refine ⟨Equiv.subtypeEquiv (extend_coeff f).mapMatrix.toEquiv (fun X => ?_)⟩
  change (_ ∧ _) ↔ (critical (rescaled V) ((extend_coeff f).mapMatrix X) ∧
    (limit ((extend_coeff f).mapMatrix X)).rank = r)
  rw [transport (extend_coeff f),d,preserves_limit,preserves_rank]

theorem contribution_eq (a : AlgebraicIndependent ℚ (flat U))
    (b : AlgebraicIndependent ℚ (flat V)) (r : ℕ) :
    contribution U r = contribution V r := by
  obtain ⟨e⟩ := stratum_equiv a b r
  exact Nat.card_congr e

theorem witnesses (m : ℕ) : ∃ U : ComplexMat m, AlgebraicIndependent ℚ (flat U) ∧
    FullDegeneration U := by
  obtain ⟨U,_,a,_,h⟩ := dense_degeneration (Pencil.generic_split m)
  exact ⟨U,a,h⟩

theorem independent_degeneration (a : AlgebraicIndependent ℚ (flat U)) : FullDegeneration U := by
  obtain ⟨V,b,_,_,_,zero,_⟩ := witnesses m
  have e := (contribution_eq a b 0).trans zero
  refine ⟨count a,fun _ c => ⟨integral_scale a c,central_at a c,rank_bound (central_at a c)⟩,
    finite_stratum a,e,?_⟩
  rw [rank_partition a,Fin.sum_univ_succ,Fin.val_zero,e]
  rfl

/-- Number of distinct field-valued solutions reducing to rank r,
including each separate lift of the same reduced matrix. -/
def weight (m r : ℕ) := contribution (witnesses m).choose r

theorem weight_eq (a : AlgebraicIndependent ℚ (flat U)) (r : ℕ) :
    weight m r = contribution U r := contribution_eq (witnesses m).choose_spec.1 a r

theorem weight_spec (a : AlgebraicIndependent ℚ (flat U)) (r : ℕ) :
    Nonempty (Stratum U r ≃ Fin (weight m r)) := by
  let := finite_stratum a r
  rw [weight_eq a,contribution]
  exact ⟨Finite.equivFin _⟩

theorem degree_by_rank (m : ℕ) :
    weight m 0 = 2^m ∧ edDegree m = 2^m + ∑ i : Fin m, weight m (i.val+1) :=
  (witnesses m).choose_spec.2.2.2.2

theorem rank_four_by_rank (d : ℕ) :
    GenericCount 4 d ↔
      d = 16 + weight 4 1 + weight 4 2 + weight 4 3 + weight 4 4 := by
  rw [generic_iff_degree,(degree_by_rank 4).2,eq_comm]
  simp [Fin.sum_univ_succ,add_assoc]

theorem rank_four_required :
    (GenericCount 4 31392 ↔
      weight 4 1 + weight 4 2 + weight 4 3 + weight 4 4 = 31376) ∧
    (GenericCount 4 65664 ↔
      weight 4 1 + weight 4 2 + weight 4 3 + weight 4 4 = 65648) := by
  rw [rank_four_by_rank,rank_four_by_rank]
  omega

end SP03.Series
end
