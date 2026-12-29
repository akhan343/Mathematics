module
public import FR11.Seven
public import Mathlib

/-!
# A rational embedding of real projective seven-space into eleven-space

The denominator is one of the strictly positive quadratic forms. Compactness
comes from the unit sphere. The last lemma computes the infinitesimal kernel
on nonzero vectors, so after passing to lines no tangent is lost.
-/

@[expose] public section
noncomputable section
open Matrix Projectivization Topology
open scoped ContDiff
namespace FR11.RationalMap
open Certificate
variable {d m : ℕ}

abbrev RP (d : ℕ) := Projectivization ℝ (Vec d)

theorem projective_compact : CompactSpace (RP d) := by
  let S := Metric.sphere (0 : Vec d) 1
  let : CompactSpace S := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  have hn (x : S) : x.val ≠ 0 := by
    intro h
    have hx := x.property
    simp [S,h] at hx
  let f : S → RP d := fun x => Projectivization.mk ℝ _ (hn x)
  have hc : Continuous f := Projectivization.continuous_mk continuous_subtypeVal hn
  have hs : Function.Surjective f := by
    intro p
    induction p using Projectivization.ind with
    | h x hx =>
      let y : S := ⟨NormedSpace.normalize x,by simpa [S] using NormedSpace.norm_normalize hx⟩
      exact ⟨y,(mk_eq_mk_iff' ℝ _ _ (hn y) hx).mpr ⟨‖x‖⁻¹,rfl⟩⟩
  constructor
  rw [← hs.range_eq]
  exact isCompact_range hc

variable (A : Family ℝ d (m+1)) (k : Fin (m+1))

def ratio (x : Vec d) : Vec m := fun i =>
  quad A x (k.succAbove i) / quad A x k

theorem homogeneous (x : Vec d) (r : ℝ) (j : Fin (m+1)) :
    quad A (r • x) j = r^2 * quad A x j := by
  simp only [quad, star_trivial, mulVec_smul, smul_dotProduct, dotProduct_smul,smul_eq_mul]
  ring

def descend : RP d → Vec m :=
  Projectivization.lift (fun x => ratio A k x.val) (by
    intro x y t h
    have ht : t ≠ 0 := by
      intro e
      exact x.property (by rw [h,e,zero_smul])
    funext i
    rw [ratio,ratio,h,homogeneous,homogeneous,mul_div_mul_left _ _ (pow_ne_zero _ ht)])

theorem positive (hp : (A k).PosDef) {x : Vec d} (hx : x ≠ 0) :
    0 < quad A x k := hp.dotProduct_mulVec_pos hx

theorem injective (hp : (A k).PosDef) (hr : Retrieves A) :
    Function.Injective (descend A k) := by
  intro p q
  induction p using Projectivization.ind with
  | h x hx =>
  induction q using Projectivization.ind with
  | h y hy =>
  intro h
  change ratio A k x = ratio A k y at h
  have hu := positive A k hp hx
  have hv := positive A k hp hy
  let r := Real.sqrt (quad A x k / quad A y k)
  have he : quad A (r • y) = quad A x := by
    funext a
    rw [homogeneous,show r^2 = quad A x k / quad A y k from Real.sq_sqrt (by positivity)]
    by_cases h' : a = k
    · rw [h',div_mul_cancel₀ _ hv.ne']
    obtain ⟨i,rfl⟩ := Fin.exists_succAbove_eq h'
    have ha := (div_eq_div_iff hu.ne' hv.ne').mp (congrFun h i)
    rw [div_mul_eq_mul_div, div_eq_iff hv.ne',ha,mul_comm]
  obtain ⟨t,_,ht⟩ := hr _ _ he
  exact (mk_eq_mk_iff' ℝ _ _ hx hy).mpr ⟨t*r, by rw [mul_smul,← ht]⟩

theorem embedding (hp : (A k).PosDef) (hr : Retrieves A) :
    IsClosedEmbedding (descend A k) := by
  let : CompactSpace (RP d) := projective_compact
  refine Continuous.isClosedEmbedding ?_ (injective A k hp hr)
  rw [Projectivization.continuous_iff]
  change Continuous (fun x : {x : Vec d // x ≠ 0} => ratio A k x.val)
  refine continuous_pi fun i => Continuous.div ?_ ?_ (fun x => (positive A k hp x.property).ne')
  all_goals
    simp only [quad,star_trivial]
    exact continuous_subtypeVal.dotProduct (continuous_const.matrix_mulVec continuous_subtypeVal)

theorem seven_space : IsClosedEmbedding (descend Eight.definite 2 : RP 8 → Vec 11) :=
  embedding _ _ (Eight.all_positive 2) Eight.definite_retrieves

theorem tangent (hp : (A k).PosDef) (hA : ∀ a, (A a).IsHermitian)
    (hr : Retrieves A) {x : Vec d} (hx : x ≠ 0) (v : Vec d)
    (h : ∀ i, deriv (fun t : ℝ => ratio A k (x + t • v) i) 0 = 0) :
    ∃ t : ℝ, v = t • x := by
  let f := fun a => x ⬝ᵥ (A a *ᵥ v)
  have hd (a) : HasDerivAt (fun t : ℝ => quad A (x+t • v) a) (2*f a) 0 := by
    have hq : (fun t : ℝ => quad A (x+t • v) a) =
        fun t : ℝ => quad A x a + t*(2*f a) + t^2 * quad A v a := by
      funext t
      simp only [quad,star_trivial,add_dotProduct,mulVec_add,mulVec_smul,
        dotProduct_add,smul_dotProduct,dotProduct_smul,smul_eq_mul,bilinear_symm (hA a) v x,f]
      ring
    rw [hq]
    simpa using! (((hasDerivAt_const (0 : ℝ) (quad A x a)).add
      ((hasDerivAt_id' (0 : ℝ)).mul_const (2*f a))).add
        (((hasDerivAt_id' (0 : ℝ)).pow 2).mul_const (quad A v a)))
  have hu := (positive A k hp hx).ne'
  have he (a) : f a * quad A x k = f k * quad A x a := by
    by_cases ha : a = k
    · rw [ha]
    obtain ⟨i,rfl⟩ := Fin.exists_succAbove_eq ha
    have hh := (hd (k.succAbove i)).div (hd k) (by simpa using hu)
    have h0 := hh.deriv.symm.trans (h i)
    simp only [zero_smul,add_zero,div_eq_zero_iff] at h0
    rcases h0 with h1 | h1
    · linarith
    · exact False.elim (pow_ne_zero 2 hu h1)
  refine ⟨f k / quad A x k,sub_eq_zero.mp ?_⟩
  refine ((retrieves_iff_nonsingular hA).mp hr x _ ?_).resolve_left hx
  intro a
  rw [mulVec_sub,dotProduct_sub,mulVec_smul,dotProduct_smul,smul_eq_mul,sub_eq_zero,
    div_mul_eq_mul_div,eq_div_iff hu]
  simpa [quad,star_trivial] using he a

theorem seven_tangent {x : Vec 8} (hx : x ≠ 0) (v : Vec 8)
    (h : ∀ i, deriv (fun t : ℝ => ratio Eight.definite 2 (x + t • v) i) 0 = 0) :
    ∃ t : ℝ, v = t • x :=
  tangent _ _ (Eight.all_positive 2) (fun a => (Eight.all_positive a).isHermitian)
    Eight.definite_retrieves hx v h

#print axioms seven_tangent
#print axioms seven_space

end FR11.RationalMap
