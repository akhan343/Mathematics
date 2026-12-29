module
public import TR31.StationaryPolynomial
public import TR31.Geometry
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Exterior powers in the heterogeneous stationary argument

For any family of matrices B_i with rows indexed by p-subsets, apply
the p-th exterior power of an independently chosen linear transformation
to each block of columns. We verify the irreducibility assumption and
the dimensions of these polynomial families over an infinite field.
-/
@[expose] public section
noncomputable section
namespace TR31.Stationary.Exterior
open Module MvPolynomial TR31.Stationary.Polynomial
open Set.powersetCard (ofFinEmbEquiv mem_range_ofFinEmbEquiv_symm_iff_mem)

variable {K ι κ : Type} [Field K] {p n : ℕ}

abbrev V (p n : ℕ) (K : Type) := Rows p n → K
abbrev End (n : ℕ) (K : Type) := Matrix (Fin n) (Fin n) K
abbrev Index (n : ℕ) := Fin n × Fin n

def coord (K : Type) [Field K] (p n : ℕ) :
    ↥(⋀[K]^p (Fin n → K)) ≃ₗ[K] V p n K :=
  ((Pi.basisFun K (Fin n)).exteriorPower p).equivFun

def action (p : ℕ) (A : End n K) : V p n K →ₗ[K] V p n K :=
  (coord K p n).toLinearMap.comp
    ((exteriorPower.map p A.mulVecLin).comp (coord K p n).symm.toLinearMap)

lemma action_mul (p : ℕ) (A B : End n K) (v : V p n K) :
    action p (A * B) v = action p A (action p B v) := by
  simp [action,Matrix.mulVecLin_mul,exteriorPower.map_comp]

lemma action_one (p n : ℕ) (K : Type) [Field K] :
    action p (1 : End n K) = LinearMap.id := by
  ext v i
  simp [action,Matrix.mulVecLin_one,exteriorPower.map_id]

abbrev idx (I : Rows p n) := ofFinEmbEquiv.symm I

lemma basis (J : Rows p n) :
    (coord K p n).symm (Pi.single J 1) =
      exteriorPower.ιMulti K p (fun a => Pi.single (idx J a) 1) := by
  unfold coord
  rw [Basis.equivFun_symm_single,exteriorPower.basis_apply]
  simp [exteriorPower.ιMulti_family,Pi.basisFun_apply,idx,Function.comp_def]

lemma basis_image (A : End n K) (J : Rows p n) :
    action p A (Pi.single J 1) = coord K p n
      (exteriorPower.ιMulti K p (fun a => A.col (idx J a))) := by
  simp [action,basis,exteriorPower.map_apply_ιMulti,Function.comp_def]

lemma minor (A : End n K) (I J : Rows p n) :
    action p A (Pi.single J 1) I = (A.submatrix (idx I) (idx J)).det := by
  rw [basis_image,coord,Basis.equivFun_apply,exteriorPower.basis_repr_apply,
    exteriorPower.ιMultiDual_apply_ιMulti,← Matrix.det_transpose]
  simp only [Basis.coord_apply, Pi.basisFun_repr]
  rfl

lemma expand (v : V p n K) : v = ∑ J, v J • (Pi.single J 1 : V p n K) := by
  ext I
  simp [Finset.sum_apply,Pi.single_apply]

def basic (I J : Rows p n) : End n K :=
  Matrix.of fun i j => ∑ a : Fin p,
    if idx J a = j then (if i = idx I a then 1 else 0) else 0

lemma basic_on (I J : Rows p n) (a : Fin p) :
    (basic I J : End n K).col (idx J a) = Pi.single (idx I a) 1 := by
  ext i
  simp [Matrix.col,basic,(idx J).injective.eq_iff,Pi.single_apply]

lemma distinct {J T : Rows p n} (h : T ≠ J) : ∃ a, idx T a ∉ Set.range (idx J) := by
  by_contra! hm
  apply h
  apply Subtype.ext
  apply Finset.eq_of_subset_of_card_le
  · intro i hi
    obtain ⟨a,rfl⟩ := (mem_range_ofFinEmbEquiv_symm_iff_mem T i).mpr hi
    exact (mem_range_ofFinEmbEquiv_symm_iff_mem J _).mp (hm a)
  · have h₁ : T.val.card = p := T.property
    have h₂ : J.val.card = p := J.property
    omega

lemma basic_off (I J : Rows p n) (T : Rows p n) (ht : T ≠ J) :
    action p (basic I J : End n K) (Pi.single T 1) = 0 := by
  obtain ⟨a,ha⟩ := distinct ht
  ext U
  rw [minor]
  apply Matrix.det_eq_zero_of_column_eq_zero a
  intro b
  have hn (i : Fin p) : idx J i ≠ idx T a := fun h => ha ⟨i,h⟩
  simp [basic,hn]

lemma elementary (I J : Rows p n) (v : V p n K) :
    action p (basic I J : End n K) v = v J • Pi.single I 1 := by
  conv => lhs; arg 2; rw [expand v]
  rw [map_sum,Finset.sum_eq_single J]
  · rw [map_smul,basis_image]
    simp only [basic_on]
    rw [← basis, LinearEquiv.apply_symm_apply]
  · intro T _ h
    rw [map_smul,basic_off I J T h,smul_zero]
  · simp

def indeterminates (n : ℕ) (K : Type) [Field K] : End n (MvPolynomial (Index n) K) :=
  Matrix.of fun i j => X (i,j)

def matrix (u : Index n → K) : End n K :=
  Matrix.of fun i j => u (i,j)

def point (A : End n K) : Index n → K := fun x => A x.1 x.2

omit [Field K] in
lemma matrix_point (A : End n K) : matrix (point A) = A := rfl

lemma eval_indeterminates (u : Index n → K) :
    (indeterminates n K).map (eval u) = matrix u := by ext; simp [matrix,indeterminates]

def polynomial (v : V p n K) (I : Rows p n) : MvPolynomial (Index n) K :=
  ∑ J, C (v J) * ((indeterminates n K).submatrix (idx I) (idx J)).det

lemma eval_polynomial (v : V p n K) (I : Rows p n) (u : Index n → K) :
    eval u (polynomial v I) = action p (matrix u) v I := by
  conv => rhs; lhs; rw [expand v]
  simp only [polynomial,map_sum,map_mul,eval_C,RingHom.map_det_submatrix,eval_indeterminates,
    map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,minor]

def system (B : ι → κ → V p n K) : Polynomial.System ι (Rows p n) κ (Index n) K :=
  fun i => Matrix.of fun I j => polynomial (B i j) I

def source (B : ι → κ → V p n K) (i : ι) := Submodule.span K (Set.range (B i))
def width (B : ι → κ → V p n K) (i : ι) := finrank K (source B i)

lemma chart_map (B : ι → κ → V p n K) (i : ι) (u : Index n → K) :
    chart (system B) i u = (source B i).map (action p (matrix u)) := by
  rw [chart,source,Submodule.map_span,← Set.range_comp]
  congr 2
  ext j I
  exact eval_polynomial (B i j) I u

lemma greatest (B : ι → κ → V p n K) (i : ι) :
    IsGreatest (Set.range fun u => (((system B) i).map (eval u)).rank) (width B i) := by
  have hr (u) : (((system B) i).map (eval u)).rank =
      finrank K ((source B i).map (action p (matrix u))) := by
    rw [← Matrix.finrank_span_range_col, ← chart_map]
    rfl
  constructor
  · exact ⟨point 1,by dsimp only; rw [hr,matrix_point,action_one,Submodule.map_id]; rfl⟩
  · rintro _ ⟨u,rfl⟩
    dsimp only; rw [hr]
    exact Submodule.finrank_map_le _ _

lemma basic_escape (W : Submodule K (V p n K)) (hW : finrank K W < Fintype.card (Rows p n))
    (v : V p n K) (hv : v ≠ 0) : ∃ A : End n K, action p A v ∉ W := by
  obtain ⟨J,hJ⟩ := Function.ne_iff.mp hv
  have hex : ∃ I, (Pi.single I 1 : V p n K) ∉ W := by
    by_contra! hall
    have htop : W = ⊤ := by
      apply Submodule.eq_top_iff'.mpr
      intro x
      rw [expand x]
      exact W.sum_mem fun i _ => W.smul_mem _ (hall i)
    rw [htop,finrank_top,finrank_pi] at hW
    exact lt_irrefl _ hW
  obtain ⟨I,hI⟩ := hex
  change v J ≠ 0 at hJ
  refine ⟨basic I J,?_⟩
  rw [elementary]
  intro hm
  exact hI (by simpa [smul_smul,inv_mul_cancel₀ hJ] using W.smul_mem (v J)⁻¹ hm)

def test (v : V p n K) (f : V p n K →ₗ[K] K) :=
  ∑ I, polynomial v I * C (f (Pi.single I 1))

lemma eval_test (v : V p n K) (f : V p n K →ₗ[K] K) (u : Index n → K) :
    eval u (test v f) = f (action p (matrix u) v) := by
  conv => rhs; arg 2; rw [expand (action p (matrix u) v)]
  simp only [test,map_sum,map_mul,eval_C,eval_polynomial,map_smul,smul_eq_mul]

lemma eval_det (u : Index n → K) :
    eval u (indeterminates n K).det = (matrix u).det := by
  rw [RingHom.map_det]; exact congrArg Matrix.det (eval_indeterminates u)

lemma det_ne (n : ℕ) (K : Type) [Field K] : (indeterminates n K).det ≠ 0 := by
  intro h
  have he := eval_det (point (1 : End n K))
  simp [h,matrix_point] at he

variable [Infinite K]

lemma simultaneous {τ : Type} {f g : MvPolynomial τ K} (hf : f ≠ 0) (hg : g ≠ 0) :
    ∃ u, eval u f ≠ 0 ∧ eval u g ≠ 0 := by
  by_contra! he
  apply mul_ne_zero hf hg
  apply MvPolynomial.funext
  intro u
  rw [map_mul,map_zero]
  by_cases hu : eval u f = 0
  · rw [hu,zero_mul]
  · rw [he u hu,mul_zero]

lemma escape (W : Submodule K (V p n K)) (hW : finrank K W < Fintype.card (Rows p n))
    (v : V p n K) (hv : v ≠ 0) : ∃ A : End n K, IsUnit A.det ∧ action p A v ∉ W := by
  obtain ⟨B,hB⟩ := basic_escape W hW v hv
  obtain ⟨f,hf,hf'⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hB inferInstance
  have h : test v f ≠ 0 := by
    intro hz
    have he := eval_test v f (point B)
    rw [hz,map_zero,matrix_point] at he
    exact hf he.symm
  obtain ⟨u,hu,hu'⟩ := simultaneous h (det_ne n K)
  rw [eval_det] at hu'
  rw [eval_test] at hu
  refine ⟨matrix u,isUnit_iff_ne_zero.mpr hu',?_⟩
  intro hm
  have hmem : f (action p (matrix u) v) ∈ W.map f := ⟨_,hm,rfl⟩
  rw [hf',Submodule.mem_bot] at hmem
  exact hu hmem

omit [Infinite K] in
def inverse (p : ℕ) (A : End n K) (h : IsUnit A.det) : V p n K ≃ₗ[K] V p n K where
  toLinearMap := action p A⁻¹
  invFun := action p A
  left_inv v := by
    change action p A (action p A⁻¹ v) = v
    rw [← action_mul,Matrix.mul_nonsing_inv _ h,action_one]
    rfl
  right_inv v := by
    change action p A⁻¹ (action p A v) = v
    rw [← action_mul,Matrix.nonsing_inv_mul _ h,action_one]
    rfl

theorem irreducible (B : ι → κ → V p n K) : Irreducible (system B) := by
  intro W hW v hv
  obtain ⟨A,hA,ha⟩ := escape W hW v hv
  refine ⟨inverse p A hA,?_,?_⟩
  · intro i u
    refine ⟨point (A⁻¹ * matrix u),?_⟩
    rw [chart_map,chart_map,matrix_point,← Submodule.map_comp]
    congr 1
    exact LinearMap.ext (action_mul p _ _)
  · rintro ⟨w,hw,rfl⟩
    apply ha
    change action p A (action p A⁻¹ w) ∈ W
    rwa [← action_mul,Matrix.mul_nonsing_inv _ hA,action_one,LinearMap.id_apply]

variable [Fintype κ] [DecidableEq ι]

theorem orbit_general (B : ι → κ → V p n K) :
    General (generic (system B)) (width B) :=
  general _ (irreducible B) _ (greatest B)

/-- The family of exterior-power translates of the given column spaces. -/
def translates (B : ι → κ → V p n K) (A : Label ι → End n K) : Family ι K (V p n K) :=
  fun a => (source B a.1).map (action p (A a))

omit [Infinite K] [DecidableEq ι] [Fintype κ] in
lemma realized_eq (B : ι → κ → V p n K) (u : Vars ι (Index n) → K) :
    realized (system B) (Function.curry u) =
    translates B (fun a => matrix (Function.curry u a)) := by
  funext a
  exact chart_map _ _ _

def invertibility (S : Samples ι) (n : ℕ) (K : Type) [Field K] :
    Polynomial.Ring ι (Index n) K :=
  ∏ a ∈ S, rename (Prod.mk a) (indeterminates n K).det

omit [Infinite K] [DecidableEq ι] in
lemma invertible_at (S : Samples ι) (u : Vars ι (Index n) → K) :
    eval u (invertibility S n K) = ∏ a ∈ S, (matrix (Function.curry u a)).det := by
  simp only [invertibility,map_prod,eval_rename,eval_det]
  rfl

omit [Infinite K] [DecidableEq ι] in
lemma invertibility_ne (S : Samples ι) (n : ℕ) (K : Type) [Field K] :
    invertibility S n K ≠ 0 := by
  intro hz
  have h := invertible_at S (Function.uncurry (fun _ => point (1 : End n K)))
  rw [hz,map_zero] at h
  change (0 : K) = ∏ _a ∈ S, (1 : End n K).det at h
  simp only [Matrix.det_one,Finset.prod_const_one] at h
  exact zero_ne_one h

omit [DecidableEq ι] in
/-- Simultaneously choose invertible transformations attaining generic rank. -/
theorem maximal_orbit (B : ι → κ → V p n K) (S : Samples ι) :
    ∃ A : Label ι → End n K, (∀ a ∈ S, (A a).det ≠ 0) ∧
      rank (translates B A) S = rank (generic (system B)) S := by
  let M := joint (system B) S
  let g := algebraMap (Polynomial.Ring ι (Index n) K) (FieldOf ι (Index n) K)
  obtain ⟨r,c,h⟩ := exists_minor_of_rank (M.map g)
  rw [← g.map_det_submatrix] at h
  have hm : (M.submatrix r c).det ≠ 0 := fun hz => h (by rw [hz,map_zero])
  obtain ⟨u,hu,hi⟩ := simultaneous hm (invertibility_ne S n K)
  rw [invertible_at,Finset.prod_ne_zero_iff] at hi
  refine ⟨fun a => matrix (Function.curry u a),hi,?_⟩
  rw [← realized_eq]
  refine le_antisymm (rank_le _ _ _) ?_
  rw [rank_generic,rank_realized]
  rw [(eval u).map_det_submatrix] at hu
  change (M.map g).rank ≤ (M.map (eval u)).rank
  simpa only [Matrix.rank_of_det_ne_zero hu,Fintype.card_fin] using
    (M.map (eval u)).rank_submatrix_le r c

theorem independent (B : ι → κ → V p n K) (S : Samples ι) {D : ℕ}
    (hD : ∀ a ∈ S, width B a.1 ≤ D)
    (h : weight (width B) S + (D-1)^2 ≤ Fintype.card (Rows p n)) :
    ∃ A : Label ι → End n K, (∀ a ∈ S, (A a).det ≠ 0) ∧
      rank (translates B A) S = weight (width B) S := by
  obtain ⟨A,hA,hg⟩ := maximal_orbit B S
  exact ⟨A,hA,hg.trans ((orbit_general B).independent S hD (by rwa [finrank_pi]))⟩

theorem filling [Fintype ι] (B : ι → κ → V p n K) (S : Samples ι) {D : ℕ}
    (hD : ∀ i, width B i ≤ D)
    (h : Fintype.card (Rows p n) + (D-1)*(∑ i, (width B i-1)) ≤ weight (width B) S) :
    ∃ A : Label ι → End n K, (∀ a ∈ S, (A a).det ≠ 0) ∧
      rank (translates B A) S = Fintype.card (Rows p n) := by
  obtain ⟨A,hA,hg⟩ := maximal_orbit B S
  have hf := (orbit_general B).filling S hD (by rwa [finrank_pi])
  rw [finrank_pi] at hf
  exact ⟨A,hA,hg.trans hf⟩

#print axioms irreducible
#print axioms orbit_general
#print axioms maximal_orbit
#print axioms independent
#print axioms filling

end TR31.Stationary.Exterior
