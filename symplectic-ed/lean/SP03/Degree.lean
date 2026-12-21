module
public import SP03.Differential

/-! The generic degree exists and is unique for every rank. The bounds
below apply to the ordinary transpose and the prescribed metric. -/
@[expose] public section
noncomputable section
namespace SP03
open Matrix MvPolynomial
variable {m n d : ℕ}

def fullEquiv (u : Coords m) :
    {x // fullSystem u x = 0} ≃ {X // critical (matrixOf u) X} :=
  Equiv.subtypeEquiv (⟨matrixOf, flat, flat_matrix, matrix_flat⟩ : Coords m ≃ ComplexMat m)
    (full_zero u)

theorem generic_iff_open : GenericCount m d ↔
    OnOpen fun u : Coords m => Nonempty ({x // fullSystem u x = 0} ≃ Fin d) := by
  constructor
  · rintro ⟨p,⟨U,h⟩,e⟩
    refine ⟨p,?_,fun u hu => ?_⟩
    · rintro rfl
      simp at h
    obtain ⟨b⟩ := e (matrixOf u) hu
    exact ⟨(fullEquiv u).trans b⟩
  · intro h
    obtain ⟨p,hp,e⟩ := h
    have ht : OnOpen fun u => eval u p ≠ 0 := ⟨p,hp,fun _ => id⟩
    obtain ⟨u,hu⟩ := ht.exists
    refine ⟨p,⟨matrixOf u,hu⟩,fun U hU => ?_⟩
    obtain ⟨b⟩ := e (flat U) hU
    exact ⟨(fullEquiv (flat U)).symm.trans b⟩

theorem free_bound {u : Coords m} (h : freeData u) (many : Many (fullSystem u) n) :
    n ≤ 2^(4*m*m) := by
  have b := simple_quadratic_bound (smooth_fixed u) (fixedQuadrics u)
    (eval_fixed u) (fixed_degree u) many (free_regular h)
  rwa [show Fintype.card (Entry m) = 4*m*m by
    simp [Entry,Idx,Fintype.card_sum,Fintype.card_prod]; ring] at b

theorem exists_degree (m : ℕ) : ∃ d ≤ 2^(4*m*m), GenericCount m d := by
  have no : ¬ OnOpen fun u => Many (runFamily (fullFamily m) u) (2^(4*m*m)+1) := by
    intro k
    obtain ⟨u,h,more⟩ := free_on_open k
    rw [run_full] at more
    exact Nat.not_succ_le_self _ (free_bound h more)
  obtain ⟨d,le,e⟩ := family_generic _ _ no
  exact ⟨d,le,generic_iff_open.mpr (e.mono fun u k => by rwa [run_full] at k)⟩

theorem degree_unique (m : ℕ) : ∃! d, GenericCount m d := by
  obtain ⟨d,_,hd⟩ := exists_degree m
  exact ⟨d,hd,fun _ h => generic_unique h hd⟩

/-- The degree, defined from the actual generic cardinality. -/
def edDegree (m : ℕ) : ℕ := Classical.choose (degree_unique m).exists
theorem degree_spec (m : ℕ) : GenericCount m (edDegree m) :=
  Classical.choose_spec (degree_unique m).exists
theorem generic_iff_degree : GenericCount m d ↔ edDegree m = d :=
  ⟨generic_unique (degree_spec m), fun e => e ▸ degree_spec m⟩

theorem degree_upper (hd : GenericCount m d) : d ≤ 2^(4*m*m) := by
  obtain ⟨b,hb,g⟩ := exists_degree m
  rwa [generic_unique hd g]

theorem rank_four_upper : edDegree 4 ≤ 2^64 := degree_upper (degree_spec 4)

theorem identity_jacobian (H : ComplexMat m) :
    linMat 1 1 H = (2:ℂ) • (std m ℂ * H) := by
  simp only [linMat,altPart,normalPart,symPart,sub_self,transpose_zero,zero_mul,
    Matrix.mul_one,Matrix.one_mul,transpose_one,zero_sub,transpose_neg,transpose_mul,
    std_transpose,transpose_transpose,neg_mul,neg_neg,two_smul]
  abel

theorem identity_regular (m : ℕ) :
    RegularAt (fullSystem (flat (1 : ComplexMat m))) (flat 1) := by
  apply regular_of_surj
  intro Y
  refine ⟨-(std m ℂ * ((2:ℂ)⁻¹ • Y)),?_⟩
  rw [matrix_flat,identity_jacobian,mul_neg,← Matrix.mul_assoc,std_square,
    neg_mul,one_mul,neg_neg,smul_inv_smul₀ (by norm_num : (2:ℂ) ≠ 0)]

theorem degree_lower (hd : GenericCount m d) : 1 ≤ d := by
  let u := flat (1 : ComplexMat m)
  have cs : ContDiff ℂ 1 (liftSystem (fullSystem (m:=m))) :=
    contDiff_fst.prodMk (full_smooth m)
  have a := cs.hasStrictFDerivAt (x:=(u,u)) one_ne_zero
  have s := lift_surj (F:=fullSystem) a.hasFDerivAt (identity_regular m)
  have root : fullSystem u u = 0 := by
    rw [full_zero,polynomial_system]
    simp [u,Sp,skew,residual]
  apply symplectic_lower_bound hd u (fun _ => u) (fun _ => 1)
  · exact fun _ => zero_lt_one
  · intro i j h
    exact (h (Subsingleton.elim i j)).elim
  · exact fun _ => root
  · exact fun _ => ⟨_,a,s⟩

theorem degree_bounds (m : ℕ) : 1 ≤ edDegree m ∧ edDegree m ≤ 2^(4*m*m) :=
  ⟨degree_lower (degree_spec m),degree_upper (degree_spec m)⟩

theorem rank_four_of_bundle_data (b₁ b₂ b₃ b₄ : ℤ)
    (identity : (edDegree 4 : ℤ) = 16 - (b₄ - 4*b₃ + 48*b₂ - 1216*b₁))
    (a : BundleResidues 100000007 b₁ b₂ b₃ b₄)
    (b : BundleResidues 200000033 b₁ b₂ b₃ b₄)
    (c : BundleResidues 90000049 b₁ b₂ b₃ b₄) :
    GenericCount 4 31392 :=
  generic_iff_degree.mpr (recover_four _ _ _ _ _ rank_four_upper identity a b c)

end SP03
end
