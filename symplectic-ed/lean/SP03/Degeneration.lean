module
public import SP03.Central

/-! An unconditional partition of the generic ED degree. The positive
rank terms count actual series solutions, not reduced points counted
without their lifting multiplicities. -/
@[expose] public section
noncomputable section
namespace SP03.Series
open Matrix
variable {m : ℕ} {U : ComplexMat m}

def Stratum (U : ComplexMat m) (r : ℕ) :=
  {X // critical (rescaled U) X ∧ (limit X).rank = r}

def contribution (U : ComplexMat m) (r : ℕ) := Nat.card (Stratum U r)

theorem finite_stratum (a : AlgebraicIndependent ℚ (flat U)) (r : ℕ) :
    Finite (Stratum U r) := by
  obtain ⟨e⟩ := count a
  let f : Stratum U r → Fin (edDegree m) := fun X => e ⟨X.val,X.property.1⟩
  exact Finite.of_injective f fun _ _ k => Subtype.ext (congrArg (fun X : Branches U => X.val) (e.injective k))

theorem rank_partition (a : AlgebraicIndependent ℚ (flat U)) :
    edDegree m = ∑ r : Fin (m+1), contribution U r := by
  let f : Branches U → Fin (m+1) :=
    fun X => ⟨(limit X.val).rank, Nat.lt_succ_of_le (rank_bound (central_at a X.property))⟩
  let b (r : Fin (m+1)) : {X // f X = r} ≃ Stratum U r :=
    { toFun := fun X => ⟨X.val.val,X.val.property,congrArg Fin.val X.property⟩
      invFun := fun X => ⟨⟨X.val,X.property.1⟩,Fin.ext X.property.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  obtain ⟨e⟩ := count a
  have inst : ∀ r : Fin (m+1), Finite (Stratum U r) := fun r => finite_stratum a r
  let g : (Σ r : Fin (m+1), Stratum U r) ≃ Fin (edDegree m) :=
    (Equiv.sigmaCongrRight fun r => (b r).symm).trans ((Equiv.sigmaFiberEquiv f).trans e)
  simpa only [Nat.card_sigma,Nat.card_fin,contribution] using (Nat.card_congr g).symm

theorem rank_zero_count (a : AlgebraicIndependent ℚ (flat U)) (s : Pencil.Split U) :
    contribution U 0 = 2^m := by
  obtain ⟨e⟩ := zero_count a s
  let g : Stratum U 0 ≃ AtZero U :=
    Equiv.subtypeEquivRight fun _ => and_congr_right fun _ => rank_zero_iff
  exact (Nat.card_congr (g.trans e)).trans (Nat.card_fin _)

theorem degree_sum (a : AlgebraicIndependent ℚ (flat U)) (s : Pencil.Split U) :
    edDegree m = 2^m + ∑ r : Fin m, contribution U (r.val+1) := by
  rw [rank_partition a,Fin.sum_univ_succ,Fin.val_zero,rank_zero_count a s]
  rfl

/-- All solutions specialize into the specified central system. -/
def FullDegeneration (U : ComplexMat m) : Prop :=
  Nonempty (Branches U ≃ Fin (edDegree m)) ∧
  (∀ X, critical (rescaled U) X → low 0 (scale X) ∧ central U (limit X) ∧ (limit X).rank ≤ m) ∧
  (∀ r, Finite (Stratum U r)) ∧
  contribution U 0 = 2^m ∧
  edDegree m = 2^m + ∑ r : Fin m, contribution U (r.val+1)

theorem full_degeneration (a : AlgebraicIndependent ℚ (flat U)) (s : Pencil.Split U) :
    FullDegeneration U :=
  ⟨count a,fun _ c => ⟨integral_scale a c,central_at a c,rank_bound (central_at a c)⟩,
    finite_stratum a,rank_zero_count a s,degree_sum a s⟩

theorem dense_degeneration {P : Coords m → Prop} (op : OnOpen P) :
    ∃ U : ComplexMat m, P (flat U) ∧ AlgebraicIndependent ℚ (flat U) ∧
      Pencil.Split U ∧ FullDegeneration U := by
  obtain ⟨u,a,_,e,s⟩ := independent_on_open (op.and (Pencil.generic_split m))
  exact ⟨matrixOf u,e,a,s,full_degeneration a s⟩

theorem rank_four_sum (U : ComplexMat 4) (a : AlgebraicIndependent ℚ (flat U)) (s : Pencil.Split U) :
    edDegree 4 = 16 + contribution U 1 + contribution U 2 + contribution U 3 + contribution U 4 := by
  rw [degree_sum a s]
  simp [Fin.sum_univ_succ,add_assoc]

theorem rank_four_partition :
    ∃ U : ComplexMat 4, AlgebraicIndependent ℚ (flat U) ∧ FullDegeneration U ∧
      (GenericCount 4 31392 ↔
        contribution U 1 + contribution U 2 + contribution U 3 + contribution U 4 = 31376) ∧
      (GenericCount 4 65664 ↔
        contribution U 1 + contribution U 2 + contribution U 3 + contribution U 4 = 65648) := by
  obtain ⟨U,_,a,s,f⟩ := dense_degeneration (Pencil.generic_split 4)
  refine ⟨U,a,f,?_⟩
  rw [generic_iff_degree,generic_iff_degree,rank_four_sum U a s]
  omega

end SP03.Series
end
