module

public import FR11.GeneralMaximum

/-!
# A kernel member whose middle eigenvalues sum to zero

The condition is odd. We prove closedness of the two weak inequalities
by projecting along the compact unit sphere, using the variational
characterization of the extreme eigenvalues.
-/

@[expose] public section
noncomputable section

open Matrix
open scoped Matrix.Norms.Elementwise

namespace FR11.RealStability.Middle

variable {d m : ℕ}

def unitVectors (d : ℕ) := {v : Fin d → ℝ | v ⬝ᵥ v = 1}

theorem compact_unit : IsCompact (unitVectors d) := by
  let E := EuclideanSpace ℝ (Fin d)
  have he : unitVectors d = WithLp.ofLp '' Metric.sphere (0:E) 1 := by
    ext v
    constructor
    · intro hv
      change v ⬝ᵥ v = 1 at hv
      refine ⟨WithLp.toLp 2 v,?_,rfl⟩
      rw [Metric.mem_sphere,dist_zero_right]
      rw [dot_norm] at hv
      nlinarith [norm_nonneg (WithLp.toLp 2 v : E)]
    · rintro ⟨u,hu,rfl⟩
      rw [Metric.mem_sphere,dist_zero_right] at hu
      change u.ofLp ⬝ᵥ u.ofLp = 1
      rw [dot_norm,WithLp.toLp_ofLp,hu,one_pow]
  rw [he]
  exact (isCompact_sphere _ _).image (PiLp.continuous_ofLp 2 _)

def side (d : ℕ) : Set (Mat d) :=
  {X | ∃ u ∈ unitVectors d, ∀ v ∈ unitVectors d,
    u ⬝ᵥ (X *ᵥ u) + v ⬝ᵥ (X *ᵥ v) ≤ trace X}

theorem closed_side : IsClosed (side d) := by
  let E := Mat d × (unitVectors d)
  let S : Set E := {p | ∀ v ∈ unitVectors d,
    p.2.val ⬝ᵥ (p.1 *ᵥ p.2.val) + v ⬝ᵥ (p.1 *ᵥ v) ≤ trace p.1}
  have hu : Continuous (fun p : E => p.2.val) := continuous_subtypeVal.comp continuous_snd
  have hs : IsClosed S := by
    unfold S
    rw [Set.ofPred_forall]
    apply isClosed_iInter
    intro v
    rw [Set.ofPred_forall]
    apply isClosed_iInter
    intro _
    exact isClosed_le ((hu.dotProduct (continuous_fst.matrix_mulVec hu)).add
      (continuous_const.dotProduct (continuous_fst.matrix_mulVec continuous_const)))
      continuous_fst.matrix_trace
  have he : side d = Prod.fst '' S := by
    ext X
    exact ⟨fun ⟨u,hu,h⟩ => ⟨(X,⟨u,hu⟩),h,rfl⟩,fun ⟨⟨_,⟨u,hu⟩⟩,h,rfl⟩ => ⟨u,hu,h⟩⟩
  rw [he]
  let _ := isCompact_iff_compactSpace.mp (compact_unit (d := d))
  exact isClosedMap_fst_of_compactSpace _ hs

theorem unitary_dot (U : unitaryGroup (Fin d) ℝ) (v w : Fin d → ℝ) :
    ((U : Mat d) *ᵥ v) ⬝ᵥ ((U : Mat d) *ᵥ w) = v ⬝ᵥ w := by
  have hu : (U : Mat d)ᵀ * (U : Mat d) = 1 := by
    simpa only [star_eq_conjTranspose,conjTranspose_eq_transpose_of_trivial]
      using Unitary.coe_star_mul_self U
  rw [← vecMul_transpose,← dotProduct_mulVec,mulVec_mulVec,hu,one_mulVec]

theorem rotate_form (U : unitaryGroup (Fin d) ℝ) (f v : Fin d → ℝ) :
    ((U : Mat d) *ᵥ v) ⬝ᵥ (rotate U f *ᵥ ((U : Mat d) *ᵥ v)) =
    ∑ i, f i * (v i)^2 := by
  rw [rotate,Unitary.conjStarAlgAut_apply,mulVec_mulVec,Matrix.mul_assoc,
    Unitary.coe_star_mul_self,mul_one,← mulVec_mulVec,unitary_dot,dotProduct]
  apply Finset.sum_congr rfl
  intro i _
  simp [mulVec_diagonal]
  ring

theorem rayleigh {X : Mat d} (hx : X.IsHermitian) (i j : Fin d)
    (hi : ∀ k, hx.eigenvalues k ≤ hx.eigenvalues i)
    (hj : ∀ k, hx.eigenvalues j ≤ hx.eigenvalues k) :
    (X ∈ side d ↔ hx.eigenvalues i + hx.eigenvalues j ≤ trace X) ∧
    (-X ∈ side d ↔ trace X ≤ hx.eigenvalues i + hx.eigenvalues j) := by
  let U := hx.eigenvectorUnitary
  let f := hx.eigenvalues
  let Q (u : Fin d → ℝ) := u ⬝ᵥ (X *ᵥ u)
  have attain (k : Fin d) : ∃ u ∈ unitVectors d, Q u = f k := by
    refine ⟨(U : Mat d) *ᵥ e k,?_,?_⟩
    · change _ ⬝ᵥ _ = 1
      rw [unitary_dot]
      simp [e]
    · unfold Q
      rw [show X = rotate U f from spectral X hx,rotate_form]
      simp [e,Pi.single_apply]
  have bound (u : Fin d → ℝ) (hu : u ∈ unitVectors d) : f j ≤ Q u ∧ Q u ≤ f i := by
    let v := ((star U : unitaryGroup (Fin d) ℝ) : Mat d) *ᵥ u
    have he : (U : Mat d) *ᵥ v = u := by
      unfold v
      rw [mulVec_mulVec,Unitary.coe_mul_star_self,one_mulVec]
    have hv : ∑ k, v k^2 = 1 := by
      have h : v ⬝ᵥ v = 1 := (unitary_dot (star U) _ _).trans hu
      simpa only [sq,dotProduct] using h
    have hq : Q u = ∑ k, f k * v k^2 := by
      conv_lhs => rw [← he]
      unfold Q
      rw [show X = rotate U f from spectral X hx,rotate_form]
    rw [hq]
    have h1 := Finset.sum_le_sum (s := Finset.univ)
      (fun k _ => mul_le_mul_of_nonneg_right (hj k) (sq_nonneg (v k)))
    have h2 := Finset.sum_le_sum (s := Finset.univ)
      (fun k _ => mul_le_mul_of_nonneg_right (hi k) (sq_nonneg (v k)))
    simp only [← Finset.mul_sum,hv,mul_one] at h1 h2
    exact ⟨h1,h2⟩
  obtain ⟨u,hu,hu'⟩ := attain i
  obtain ⟨v,hv,hv'⟩ := attain j
  change (X ∈ side d ↔ f i + f j ≤ trace X) ∧
    (-X ∈ side d ↔ trace X ≤ f i + f j)
  have neg (w : Fin d → ℝ) : w ⬝ᵥ ((-X) *ᵥ w) = -Q w := by
    rw [neg_mulVec,dotProduct_neg]
  constructor
  · constructor
    · rintro ⟨w,hw,h⟩
      have hh : Q w + Q u ≤ trace X := h u hu
      linarith [(bound w hw).1]
    · intro h
      refine ⟨v,hv,fun w hw => ?_⟩
      change Q v + Q w ≤ _
      linarith [(bound w hw).2]
  · constructor
    · rintro ⟨w,hw,h⟩
      have hh := h v hv
      rw [neg,neg,trace_neg] at hh
      linarith [(bound w hw).2]
    · intro h
      refine ⟨u,hu,fun w hw => ?_⟩
      rw [neg,neg,trace_neg]
      linarith [(bound w hw).1]

theorem indices {X : Mat d} (hd : 0 < d) (hx : X.IsHermitian) :
    ∃ i j, (∀ k, hx.eigenvalues k ≤ hx.eigenvalues i) ∧
      (∀ k, hx.eigenvalues j ≤ hx.eigenvalues k) := by
  have hu : (Finset.univ : Finset (Fin d)).Nonempty := ⟨⟨0,hd⟩,Finset.mem_univ _⟩
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image _ hx.eigenvalues hu
  obtain ⟨j,_,hj⟩ := Finset.exists_min_image _ hx.eigenvalues hu
  exact ⟨i,j,fun k => hi k (Finset.mem_univ _),fun k => hj k (Finset.mem_univ _)⟩

theorem middle {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (hd : 0 < d) (F : E →ₗ[ℝ] Mat d) (hh : ∀ x, (F x).IsHermitian)
    (hn : 1 < Module.finrank ℝ E) :
    ∃ x : E, x ≠ 0 ∧ F x ∈ side d ∧ -F x ∈ side d := by
  have hc := isConnected_compl_singleton_of_one_lt_rank
    (Module.one_lt_rank_of_one_lt_finrank hn) (0 : E)
  let T := F ⁻¹' side d
  let T' := (-F) ⁻¹' side d
  have ht : IsClosed T := closed_side.preimage F.continuous_of_finiteDimensional
  have ht' : IsClosed T' := closed_side.preimage (-F).continuous_of_finiteDimensional
  have he : ({0} : Set E)ᶜ ⊆ T ∪ T' := by
    intro x _
    obtain ⟨i,j,hi,hj⟩ := indices hd (hh x)
    obtain ⟨ha,hb⟩ := rayleigh (hh x) i j hi hj
    exact (le_total _ _).imp ha.mpr hb.mpr
  have h1 : (({0} : Set E)ᶜ ∩ T).Nonempty := by
    obtain ⟨x,hx⟩ := hc.nonempty
    rcases he hx with h|h
    · exact ⟨x,hx,h⟩
    · exact ⟨-x,neg_ne_zero.mpr (show x ≠ 0 from hx),by
        change F (-x) ∈ side d
        rw [map_neg]
        exact h⟩
  have h2 : (({0} : Set E)ᶜ ∩ T').Nonempty := by
    obtain ⟨x,hx,h⟩ := h1
    refine ⟨-x,neg_ne_zero.mpr (show x ≠ 0 from hx),?_⟩
    change -F (-x) ∈ side d
    rwa [map_neg, neg_neg]
  exact isPreconnected_closed_iff.mp hc.isPreconnected T T' ht ht' he h1 h2

def kernelMap (A : Family ℝ d m) := (linearMeasurement A).comp (decode d)

theorem unrestricted (A : Family ℝ d m) (hd : 0 < d) (hm : m+1 < ambient d) :
    ∃ X : Mat d, X.IsHermitian ∧ X ≠ 0 ∧ linearMeasurement A X = 0 ∧
      X ∈ side d ∧ -X ∈ side d := by
  let F := kernelMap A
  let E := LinearMap.ker F
  have hr := F.range.finrank_le
  rw [Module.finrank_pi,Fintype.card_fin] at hr
  have hf := F.finrank_range_add_finrank_ker
  rw [dimension] at hf
  have hn : 1 < Module.finrank ℝ E := by unfold E; omega
  obtain ⟨x,hx,h1,h2⟩ := middle hd ((decode d).comp E.subtype)
    (fun _ => decode_hermitian _) hn
  refine ⟨decode d x.val,decode_hermitian _,?_,LinearMap.mem_ker.mp x.property,h1,h2⟩
  intro he
  exact hx (Subtype.ext (decode_injective (he.trans (map_zero (decode d)).symm)))

theorem traceless_kernel (A : Family ℝ d m) (hd : 0 < d) (hm : m+2 < ambient d) :
    ∃ X : Mat d, X.IsHermitian ∧ X ≠ 0 ∧ linearMeasurement A X = 0 ∧
      X ∈ side d ∧ -X ∈ side d ∧ trace X = 0 := by
  have hn : 1 < Module.finrank ℝ (Traceless A) := by
    have := augmented_nullity A
    omega
  obtain ⟨x,hx,h1,h2⟩ := middle hd (represent A) (fun _ => decode_hermitian _) hn
  exact ⟨represent A x,decode_hermitian _,represent_ne hx,
    congrArg Prod.snd (LinearMap.mem_ker.mp x.property),h1,h2,traceless x⟩

end FR11.RealStability.Middle
