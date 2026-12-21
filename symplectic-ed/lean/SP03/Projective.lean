module
public import SP03.Independent
public import Mathlib.LinearAlgebra.Matrix.Rank

/-! A two-degree homogeneous certificate for finitely many distinct
projective points. Interpolation needs no radicality of the equations. -/
@[expose] public section
noncomputable section
namespace SP03
namespace Projective
open Module Matrix
variable {I σ κ ρ τ : Type} [Fintype I]

/-- Coordinates of a list of nonzero vectors, distinct up to scaling. -/
structure Separated (z : σ → I → ℂ) : Prop where
  active : ∀ i, ∃ a, z a i ≠ 0
  distinct : ∀ i j, i ≠ j → ∃ a b, z a i * z b j ≠ z b i * z a j

/-- Multiplication by any coordinate lands in h times the given space.
This includes products whose second factor has arbitrary coefficients. -/
def Stable (z : σ → I → ℂ) (h : I → ℂ) (W : Submodule ℂ (I → ℂ)) :=
  ∀ a, ∀ f ∈ W, ∃ g ∈ W, z a * f = h * g

theorem interpolate_projective {z : σ → I → ℂ} (s : Separated z)
    {h : I → ℂ} {W : Submodule ℂ (I → ℂ)}
    (cover : ∀ i, ∃ f ∈ W, f i ≠ 0) (st : Stable z h W) : W = ⊤ := by
  classical
  have hn (i) : h i ≠ 0 := by
    obtain ⟨a,ha⟩ := s.active i
    obtain ⟨f,hf,n⟩ := cover i
    obtain ⟨g,_,e⟩ := st a f hf
    exact left_ne_zero_of_mul (show h i * g i ≠ 0 from
      (congrFun e i).symm.trans_ne (mul_ne_zero ha n))
  have delta (i : I) (S : Finset I) :
      ∃ f ∈ W, f i ≠ 0 ∧ ∀ j ∈ S, i ≠ j → f j = 0 := by
    induction S using Finset.induction_on with
    | empty =>
      obtain ⟨f,hf,n⟩ := cover i
      exact ⟨f,hf,n,by simp⟩
    | @insert j S _ ih =>
      obtain ⟨f,hf,n,e⟩ := ih
      by_cases ij : i = j
      · exact ⟨f,hf,n,by simpa [ij] using e⟩
      obtain ⟨a,b,ne⟩ := s.distinct i j ij
      obtain ⟨u,hu,ue⟩ := st a f hf
      obtain ⟨v,hv,ve⟩ := st b f hf
      let g := z b j • u - z a j • v
      have id (k) : h k * g k = (z a k * z b j - z b k * z a j) * f k := by
        have ua : h k * u k = z a k * f k := (congrFun ue k).symm
        have vb : h k * v k = z b k * f k := (congrFun ve k).symm
        simp only [g,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
        rw [mul_sub,mul_left_comm (h k),ua,mul_left_comm (h k),vb]
        ring
      refine ⟨g,W.sub_mem (W.smul_mem _ hu) (W.smul_mem _ hv),?_,?_⟩
      · exact right_ne_zero_of_mul ((id i).trans_ne (mul_ne_zero (sub_ne_zero.mpr ne) n))
      intro k hk ik
      apply (mul_eq_zero.mp (show h k * g k = 0 from ?_)).resolve_left (hn k)
      rw [id]
      rcases Finset.mem_insert.mp hk with rfl|hk
      · ring
      · rw [e k hk ik,mul_zero]
  apply Submodule.eq_top_iff'.mpr
  intro y
  rw [← Finset.univ_sum_single y]
  apply W.sum_mem
  intro i _
  obtain ⟨f,hf,n,e⟩ := delta i Finset.univ
  have eq : Pi.single i (y i) = (y i / f i) • f := by
    funext j
    by_cases h : i = j
    · subst j
      simp [div_mul_cancel₀ _ n]
    · simp [h,e j (Finset.mem_univ _) h]
  exact eq.symm ▸ W.smul_mem _ hf

variable [Fintype κ] [Fintype ρ] [Fintype τ] [DecidableEq ρ] [DecidableEq τ]

/-- Quartic evaluation space, stated for any degree and any list of columns. -/
def evaluation (w : κ → I → ℂ) : (κ → ℂ) →ₗ[ℂ] (I → ℂ) where
  toFun x := ∑ j, x j • w j
  map_add' x y := by simp [add_smul,Finset.sum_add_distrib]
  map_smul' c x := by simp [Finset.smul_sum,smul_smul]

omit [Fintype I] in
theorem mem_evaluation (w : κ → I → ℂ) (j : κ) : w j ∈ (evaluation w).range := by
  classical
  refine ⟨Pi.single j 1,?_⟩
  simp [evaluation,Pi.single_apply]

omit [Fintype I] in
theorem rank_cut (w : κ → I → ℂ) (R : Matrix ρ κ ℂ) (c : ρ → κ)
    (minor : (R.submatrix id c).det ≠ 0)
    (rel : ∀ i, ∑ j, R i j • w j = 0) :
    finrank ℂ (evaluation w).range + Fintype.card ρ ≤ Fintype.card κ := by
  have low : Fintype.card ρ ≤ R.rank := by
    rw [← Matrix.rank_of_det_ne_zero minor]
    exact Matrix.rank_submatrix_le _ _ _
  have sub : Rᵀ.mulVecLin.range ≤ (evaluation w).ker := by
    rintro _ ⟨v,rfl⟩
    rw [LinearMap.mem_ker]
    change ∑ j, (∑ i, R i j * v i) • w j = 0
    simp only [Finset.sum_smul]
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun i _ => by
      simp_rw [mul_comm _ (v i),← smul_smul,← Finset.smul_sum,rel,smul_zero]
  have r : finrank ℂ Rᵀ.mulVecLin.range = R.rank :=
    (finrank_range_mulVecLin _).trans (rank_transpose R)
  have k := Submodule.finrank_mono sub
  rw [r] at k
  have e := (evaluation w).finrank_range_add_finrank_ker
  rw [finrank_fintype_fun_eq_card] at e
  omega

omit [Fintype I] in
theorem pull_back_minor (W : Submodule ℂ (I → ℂ))
    (v : τ → I → ℂ) (M : Matrix τ τ ℂ) (ne : M.det ≠ 0)
    (h : ∀ i, ∑ j, M i j • v j ∈ W) (j : τ) : v j ∈ W := by
  have sur : Function.Surjective Mᵀ.mulVec :=
    Matrix.mulVec_surjective_iff_rank_eq_card.mpr
      (Matrix.rank_of_det_ne_zero (by rwa [det_transpose]))
  obtain ⟨a,ha⟩ := sur (Pi.single j 1)
  have t := W.sum_mem (t:=Finset.univ) (fun i _ => W.smul_mem (a i) (h i))
  simp only [Finset.smul_sum,smul_smul] at t
  rw [Finset.sum_comm] at t
  have e (k : τ) : ∑ i, a i * M i k = (Pi.single j 1 : τ → ℂ) k := by
    simp_rw [mul_comm (a _)]
    exact congrFun ha k
  simp only [← Finset.sum_smul,e] at t
  simpa [Pi.single_apply] using t

omit [Fintype I] in
theorem stable_of_products (z : σ → I → ℂ) (h : I → ℂ)
    (w : κ → I → ℂ) (v : τ → I → ℂ)
    (M : Matrix τ τ ℂ) (ne : M.det ≠ 0)
    (reduce : ∀ i, ∃ g ∈ (evaluation w).range, ∑ j, M i j • v j = h * g)
    (products : ∀ a j, ∃ u ∈ (evaluation w).range,
      ∃ l ∈ (evaluation v).range, z a * w j = h * u + l) :
    Stable z h (evaluation w).range := by
  let W := (evaluation w).range
  let V := W.map (LinearMap.mul ℂ (I → ℂ) h)
  have small : (evaluation v).range ≤ V := by
    have hv := pull_back_minor V v M ne fun i => by
      obtain ⟨g,hg,q⟩ := reduce i
      exact ⟨g,hg,q.symm⟩
    rintro _ ⟨c,rfl⟩
    exact V.sum_mem fun j _ => V.smul_mem (c j) (hv j)
  have base (a j) : z a * w j ∈ V := by
    obtain ⟨u,hu,l,hl,e⟩ := products a j
    rw [e]
    exact V.add_mem ⟨u,hu,rfl⟩ (small hl)
  rintro a _ ⟨c,rfl⟩
  have mem : z a * evaluation w c ∈ V := by
    change z a * ∑ i, c i • w i ∈ V
    rw [Finset.mul_sum]
    refine V.sum_mem fun i _ => ?_
    rw [mul_smul_comm]
    exact V.smul_mem _ (base a i)
  obtain ⟨g,hg,e⟩ := mem
  exact ⟨g,hg,e.symm⟩

/-- Two determinant tests. The first bounds the dimension of the evaluation
space and the second controls products in the next degree. -/
theorem two_minors {z : σ → I → ℂ} (s : Separated z)
    (h : I → ℂ) (w : κ → I → ℂ) (v : τ → I → ℂ)
    (R : Matrix ρ κ ℂ) (c : ρ → κ) (M : Matrix τ τ ℂ)
    (low : (R.submatrix id c).det ≠ 0) (high : M.det ≠ 0)
    (cover : ∀ i, ∃ j, w j i ≠ 0)
    (rel : ∀ i, ∑ j, R i j • w j = 0)
    (reduce : ∀ i, ∃ g ∈ (evaluation w).range, ∑ j, M i j • v j = h * g)
    (products : ∀ a j, ∃ u ∈ (evaluation w).range,
      ∃ l ∈ (evaluation v).range, z a * w j = h * u + l) :
    Fintype.card I + Fintype.card ρ ≤ Fintype.card κ := by
  have cov (i) : ∃ f ∈ (evaluation w).range, f i ≠ 0 := by
    obtain ⟨j,hj⟩ := cover i
    exact ⟨_,mem_evaluation w j,hj⟩
  have top := interpolate_projective s cov (stable_of_products z h w v M high reduce products)
  have b := rank_cut w R c low rel
  rwa [top,finrank_top,finrank_fintype_fun_eq_card] at b

end Projective
end SP03
end
