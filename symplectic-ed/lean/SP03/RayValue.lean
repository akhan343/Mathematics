module
public import SP03.RayFiber
public import SP03.InitialProduct

/-! Even when the matrix has a pole, its squared distance extends regularly at zero. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Ray
open Matrix Gauge.Plane.Pole

variable {m : ℕ} {U Z : Mat m F} {D : ComplexMat m} {p q : ℚ}

theorem series_envelope (c : critical U Z) (d : Derivation ℚ F F) :
    d (value U Z) = 2 * pairing (U-Z) (md d U) := by
  have k : pairing (U-Z) (md d Z)=0 := by
    obtain ⟨H,t,g⟩ := md_tangent d c.1
    rw [g]; exact c.2 H t
  rw [envelope,← neg_sub U Z,pairing,transpose_neg,Matrix.neg_mul,trace_neg,Matrix.mul_sub,trace_sub,
    show ((U-Z)ᵀ*md d Z).trace=0 from k,zero_sub,neg_neg]
  rfl

theorem low_pair (l : low p U) (r : low q Z) (h : 0≤p+q) : pairing U Z ∈ integral := by
  have w := (l.tr.mul r).mono h
  apply (band_iff (k:=0)).mpr
  intro i k
  rw [Int.cast_zero] at k
  simp only [pairing,trace,diag_apply,HahnSeries.coeff_sum,w _ _ _ k,Finset.sum_const_zero]

theorem integral_value (c : critical U Z) (b : low p U) (u : 0≤p) (l : low (-p) Z) :
    value U Z ∈ integral := by
  apply order_laws.euler (i:=0) (le_refl _)
  rw [series_envelope c]
  exact integral.mul_mem (show (2:F)∈integral from by norm_num) (low_pair
    ((b.mono ((neg_nonpos.mpr u).trans u)).sub l) (low_diff _ _ b) (by simp))

theorem residue_diff (c : critical U Z) (b : low p U) (u : 0<p) (l : low (-p) Z)
    (d : Derivation ℚ ℂ ℂ) :
    d ((value U Z).coeff 0) = -2 * pairing (part (-p) Z) (md d (part p U)) := by
  have y := congrArg (fun x : F => x.coeff 0) (series_envelope c (differentiate 0 d))
  have k := first_pair ((b.mono (neg_lt_self u).le).sub l) (low_diff 0 d b)
  rw [neg_add_cancel,part_sub,low_iff.mp b _ (neg_lt_self u),zero_sub,first_diff] at k
  simp only [coeff_diff,zero_mul,zero_add,two_mul,HahnSeries.coeff_add,k] at y
  rw [y,pairing,transpose_neg,Matrix.neg_mul,trace_neg,pairing]
  ring


theorem constant_iff {x : ℂ} : IsAlgebraic ℚ x ↔ ∀ d : Derivation ℚ ℂ ℂ, d x=0 := by
  constructor
  · intro h d
    by_contra n
    apply diff_transcendental d n (⊥ : Subalgebra ℚ ℂ) _ (h.extendScalars (algebraMap ℚ ↥(⊥ : Subalgebra ℚ ℂ)).injective)
    intro y e
    obtain ⟨r,rfl⟩ := Algebra.mem_bot.mp e
    exact d.map_algebraMap r
  · intro h
    by_contra n
    have a : AlgebraicIndependent ℚ (fun _ : Unit => x) :=
      algebraicIndependent_unique_type_iff.mpr n
    obtain ⟨d,w⟩ := independent_free a (fun _ => 1)
    exact one_ne_zero ((w ()).symm.trans (h d))

theorem bounded_iff (c : critical U Z) (b : low p U) (u : 0<p)
    (a : AlgebraicIndependent ℚ (flat (part p U))) :
    low 0 Z ↔ IsAlgebraic ℚ ((value U Z).coeff 0) := by
  have l := order_floor c b a
  rw [abs_of_pos u] at l
  rw [constant_iff]
  constructor
  · intro h d
    rw [residue_diff c b u l,low_iff.mp h _ (neg_neg_of_pos u),pairing,transpose_zero,
      zero_mul,trace_zero,mul_zero]
  intro h
  rcases shrinking_dichotomy c b u a with t | ⟨_,n,_⟩
  · exact t
  exfalso
  apply n
  ext i j
  obtain ⟨d,w⟩ := independent_free a (flat (Matrix.single i j 1))
  have e : md d (part p U)=Matrix.single i j 1 := Matrix.ext fun k l => w (k,l)
  have k := h d
  rw [residue_diff c b u l,e,pairing,trace_mul_comm,trace_single_mul,one_smul,transpose_apply] at k
  exact (mul_eq_zero.mp k).resolve_left (by norm_num)

theorem same_residue_matrix {Y : Mat m F} (c : critical U Z) (e : critical U Y)
    (b : low p U) (u : 0<p) (a : AlgebraicIndependent ℚ (flat (part p U)))
    (h : (value U Z).coeff 0=(value U Y).coeff 0) : part (-p) Z = part (-p) Y := by
  have l := order_floor c b a
  have r := order_floor e b a
  rw [abs_of_pos u] at l r
  ext i j
  obtain ⟨d,w⟩ := independent_free a (flat (Matrix.single i j 1))
  have f : md d (part p U)=Matrix.single i j 1 := Matrix.ext fun k l => w (k,l)
  have k := congrArg d h
  rw [residue_diff c b u l,residue_diff e b u r,f,pairing,pairing,trace_mul_comm,
    trace_single_mul,one_smul,transpose_apply,trace_mul_comm,trace_single_mul,one_smul,
    transpose_apply] at k
  exact mul_left_cancel₀ (by norm_num : (-2:ℂ)≠0) k

end SP03.Series.Ray
end
