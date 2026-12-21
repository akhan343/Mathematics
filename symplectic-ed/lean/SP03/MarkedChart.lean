module
public import SP03.CentralOne

/-! A rational chart on the incidence variety of a marked rank-one
central matrix. The encoded tuple has exactly as many entries as U. -/
@[expose] public section
noncomputable section
namespace SP03.Series
open Matrix
open Cardinal Set AlgebraicIndependent in
theorem independent_parameters {ι : Type} [Finite ι] {u v : ι → ℂ}
    (a : AlgebraicIndependent ℚ u)
    (h : ∀ i, u i ∈ Algebra.adjoin ℚ (Set.range v)) :
    AlgebraicIndependent ℚ v := by
  let M := matroid ℚ ℂ
  have s : range u ⊆ M.closure (range v) := by
    rw [show M = _ from rfl,matroid_closure_eq]
    rintro _ ⟨i,rfl⟩
    exact isAlgebraic_algebraMap (A:=ℂ) (⟨_,h i⟩ : Algebra.adjoin ℚ (range v))
  have i : M.Indep (range u) := a.to_subtype_range
  obtain ⟨B,b⟩ := M.exists_isBasis (range v) (by simp [M])
  have l : #ι ≤ #B := by
    rw [b.cardinalMk_eq_cRk,← M.cRk_closure]
    exact (mk_le_of_injective (show Function.Injective (rangeFactorization u) from
      fun _ _ k => a.injective (congrArg Subtype.val k))).trans (i.cardinalMk_le_cRk_of_subset s)
  have fin : B.Finite := (finite_range v).subset b.subset
  let := fin.to_subtype
  have t : Nat.card ι ≤ Nat.card B :=
    Cardinal.toNat_le_toNat l (lt_aleph0_of_finite _)
  have f : Nat.card B ≤ Nat.card (range v) :=
    Nat.card_le_card_of_injective _ (inclusion_injective b.subset)
  have e : B = range v := by
    apply Set.eq_of_subset_of_ncard_le b.subset
    rw [← Nat.card_coe_set_eq,← Nat.card_coe_set_eq]
    exact (Nat.card_le_card_of_surjective _ rangeFactorization_surjective).trans t
  have j := (rangeFactorization_surjective (f:=v)).bijective_of_nat_card_le (t.trans f)
  apply AlgebraicIndependent.of_subtype_range (fun _ _ k => j.1 (Subtype.ext k))
  exact (show M.Indep (range v) from e ▸ b.indep)

variable {m : ℕ} {U Z : ComplexMat m} {r c : Idx m}

/-- The pivot row stores the row of Z. The pivot column outside that row
stores column ratios. The remaining rectangle stores rescaled residuals. -/
def encodeOne (r c : Idx m) (U Z : ComplexMat m) : Coords m :=
  fun ij => if ij.1 = r then Z r ij.2 else
    if ij.2 = c then Z ij.1 c / Z r c else (U-Z) ij.1 ij.2 / Z r c

def colFactor (r c : Idx m) (v : Coords m) (i : Idx m) :=
  if i = r then (1:ℂ) else v (i,c)

def lowRows (r c : Idx m) (v : Coords m) (i j : Idx m) :=
  if j = c then -∑ k ∈ Finset.univ.erase c, v (i,k) * v (r,k)
  else v (i,j) * v (r,c)

def normalEntry (r c : Idx m) (v : Coords m) (i j : Idx m) :=
  if i = r then -∑ k ∈ Finset.univ.erase r, lowRows r c v k j * colFactor r c v k
  else lowRows r c v i j

def dataEntry (r c : Idx m) (v : Coords m) (i j : Idx m) :=
  colFactor r c v i * v (r,j) + normalEntry r c v i j

theorem decode_Z (h : Z.rank = 1) (p : Z r c ≠ 0) (U : ComplexMat m) (i j : Idx m) :
    Z i j = colFactor r c (encodeOne r c U Z) i * encodeOne r c U Z (r,j) := by
  by_cases e : i = r
  · simp [colFactor,encodeOne,e]
  simp only [colFactor,encodeOne,ite_eq_right e,ite_true]
  rw [div_mul_eq_mul_div,eq_div_iff p]
  obtain ⟨L,R,f⟩ := Z.exists_eq_mul_of_rank_le h.le
  simp [f,Matrix.mul_apply]
  ring

theorem decode_low (g : central U Z) (h : Z.rank = 1) (p : Z r c ≠ 0)
    (i j : Idx m) (n : i ≠ r) :
    (U-Z) i j = lowRows r c (encodeOne r c U Z) i j := by
  by_cases e : j = c
  · subst j
    have a := congrArg (fun M => M i r) ((central_small h).mp g).2
    rw [Matrix.zero_apply,Matrix.mul_apply,← Finset.add_sum_erase _ _ (Finset.mem_univ c)] at a
    simp only [transpose_apply] at a
    apply mul_right_cancel₀ p
    rw [eq_neg_of_add_eq_zero_left a,lowRows,ite_eq_left rfl,neg_mul,Finset.sum_mul]
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    have l := (Finset.mem_erase.mp hj).1
    simp only [encodeOne,ite_eq_right n,ite_eq_right l,ite_true]
    rw [div_mul_eq_mul_div,div_mul_cancel₀ _ p]
  · simp [lowRows,encodeOne,n,e,div_mul_cancel₀ _ p]

theorem decode_normal (g : central U Z) (h : Z.rank = 1) (p : Z r c ≠ 0) (i j : Idx m) :
    (U-Z) i j = normalEntry r c (encodeOne r c U Z) i j := by
  by_cases n : i = r
  · subst i
    have a := congrArg (fun M => M j c) ((central_small h).mp g).1
    rw [Matrix.zero_apply,Matrix.mul_apply,← Finset.add_sum_erase _ _ (Finset.mem_univ r)] at a
    simp only [transpose_apply] at a
    apply mul_right_cancel₀ p
    rw [eq_neg_of_add_eq_zero_left a,normalEntry,ite_eq_left rfl,neg_mul,Finset.sum_mul]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    rw [← decode_low g h p i j (Finset.mem_erase.mp hi).1,mul_assoc]
    simp [colFactor,encodeOne,(Finset.mem_erase.mp hi).1,div_mul_cancel₀ _ p]
  · rw [normalEntry,ite_eq_right n,decode_low g h p _ _ n]

theorem decode_U (g : central U Z) (h : Z.rank = 1) (p : Z r c ≠ 0) (i j : Idx m) :
    U i j = dataEntry r c (encodeOne r c U Z) i j := by
  rw [dataEntry,← decode_Z h p,← decode_normal g h p,Matrix.sub_apply,add_sub_cancel]

theorem data_mem (v : Coords m) (r c i j : Idx m) :
    dataEntry r c v i j ∈ Algebra.adjoin ℚ (Set.range v) := by
  let A := Algebra.adjoin ℚ (Set.range v)
  have w (i j : Idx m) : v (i,j) ∈ A := Algebra.subset_adjoin ⟨_,rfl⟩
  have k (t : Idx m) : colFactor r c v t ∈ A := by
    unfold colFactor
    split
    · exact one_mem _
    · exact w _ _
  have l (t : Idx m) : lowRows r c v t j ∈ A := by
    unfold lowRows
    split
    · exact A.neg_mem (A.sum_mem fun _ _ => A.mul_mem (w _ _) (w _ _))
    · exact A.mul_mem (w _ _) (w _ _)
  apply A.add_mem (A.mul_mem (k _) (w _ _))
  unfold normalEntry
  split
  · exact A.neg_mem (A.sum_mem fun _ _ => A.mul_mem (l _) (k _))
  · exact l _

theorem encode_independent (a : AlgebraicIndependent ℚ (flat U)) (z : CentreOne U)
    (p : z.val r c ≠ 0) : AlgebraicIndependent ℚ (encodeOne r c U z.val) := by
  apply independent_parameters a
  rintro ⟨i,j⟩
  rw [flat,decode_U z.property.1 z.property.2 p]
  exact data_mem _ _ _ _ _

theorem every_pivot (a : AlgebraicIndependent ℚ (flat U)) (z : CentreOne U)
    (i j : Idx m) : z.val i j ≠ 0 := by
  have nz : z.val ≠ 0 := fun e => by simpa [e] using z.property.2
  obtain ⟨r,c,p⟩ : ∃ r c, z.val r c ≠ 0 := by
    by_contra! e
    exact nz (Matrix.ext e)
  have w := encode_independent a z p
  rw [decode_Z z.property.2 p U]
  apply mul_ne_zero _ (w.ne_zero _)
  rw [colFactor]
  split
  · exact one_ne_zero
  · exact w.ne_zero _

theorem map_entries {v w : Coords m} (f : ℂ ≃+* ℂ) (e : ∀ k, f (v k) = w k)
    (r c i j : Idx m) :
    f (dataEntry r c v i j) = dataEntry r c w i j ∧
    f (colFactor r c v i * v (r,j)) = colFactor r c w i * w (r,j) := by
  simp only [dataEntry,normalEntry,lowRows,colFactor,map_add,map_mul,map_neg,map_sum,
    apply_ite f,map_one,e,and_self]

theorem marked_conjugate {V : ComplexMat m} (a : AlgebraicIndependent ℚ (flat U))
    (b : AlgebraicIndependent ℚ (flat V)) (z : CentreOne U) (w : CentreOne V) :
    ∃ f : ℂ ≃+* ℂ, f.mapMatrix U = V ∧ f.mapMatrix z.val = w.val := by
  have nz : z.val ≠ 0 := fun e => by simpa [e] using z.property.2
  obtain ⟨r,c,p⟩ : ∃ r c, z.val r c ≠ 0 := by
    by_contra! e
    exact nz (Matrix.ext e)
  have q := every_pivot b w r c
  obtain ⟨f,e⟩ := conjugate (encode_independent a z p) (encode_independent b w q)
  refine ⟨f,Matrix.ext fun i j => ?_,Matrix.ext fun i j => ?_⟩
  · change f (U i j) = V i j
    rw [decode_U z.property.1 z.property.2 p,decode_U w.property.1 w.property.2 q]
    exact (map_entries f e _ _ _ _).1
  · change f (z.val i j) = w.val i j
    rw [decode_Z z.property.2 p U,decode_Z w.property.2 q V]
    exact (map_entries f e _ _ _ _).2

end SP03.Series
end
