module
public import RA18.Dual
@[expose] public section

/-! Strict separation in the symmetric matrix space with one extra scalar.
The scalar makes both positivity and the common level strict. -/
open Matrix Finset
noncomputable section
namespace RA18
variable {ι : Type} [Fintype ι] {r : ℕ}

abbrev Box (r : ℕ) := (Fin r → Fin r → ℝ) × ℝ

def outer (x : Fin r → ℝ) := fun i j => x i * x j

def quadEval (x : Fin r → ℝ) : Box r →ₗ[ℝ] ℝ where
  toFun b := ∑ i, ∑ j, x i * x j * b.1 i j
  map_add' b c := by simp [mul_add,sum_add_distrib]
  map_smul' a b := by simp [mul_sum,mul_left_comm]

lemma quadEval_outer (x y : Fin r → ℝ) (a : ℝ) :
    quadEval x (outer y,a) = (y ⬝ᵥ x)^2 := by
  simp only [quadEval,LinearMap.coe_mk,AddHom.coe_mk,outer,dotProduct,sq,sum_mul,mul_sum]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  ring

def tracePlus (b : Box r) := (∑ i, b.1 i i) + b.2

def slice (r : ℕ) : Set (Box r) :=
  Set.Icc (-1) 1 ∩ {b | 0 ≤ b.2 ∧ tracePlus b = 1 ∧ ∀ x, 0 ≤ quadEval x b}

lemma slice_compact (r : ℕ) : IsCompact (slice r) := by
  apply isCompact_Icc.inter_right
  simp only [Set.ofPred_and]
  apply (isClosed_le continuous_const continuous_snd).inter
  apply (isClosed_eq (show Continuous (@tracePlus r) by unfold tracePlus; fun_prop)
    continuous_const).inter
  rw [Set.ofPred_forall]
  exact isClosed_iInter fun x =>
    isClosed_le continuous_const (quadEval x).continuous_of_finiteDimensional

lemma slice_convex (r : ℕ) : Convex ℝ (slice r) := by
  apply (convex_Icc _ _).inter
  rintro x ⟨hx,ht,hp⟩ y ⟨hy,hs,hq⟩ a b ha hb hab
  refine ⟨add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy),?_,fun z => ?_⟩
  · change tracePlus (a • x + b • y) = 1
    unfold tracePlus at *
    simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,Pi.add_apply,
      Pi.smul_apply,smul_eq_mul,sum_add_distrib,← mul_sum]
    linear_combination a * ht + b * hs + hab
  · rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
    exact add_nonneg (mul_nonneg ha (hp _)) (mul_nonneg hb (hq _))

lemma slice_one (r : ℕ) : ((0,1) : Box r) ∈ slice r := by
  refine ⟨⟨⟨?_,by norm_num⟩,⟨?_,le_rfl⟩⟩,zero_le_one,by simp [tracePlus],?_⟩
  · intro i j; change -(1:ℝ) ≤ 0; norm_num
  · intro i j; exact zero_le_one
  intro x
  simp [quadEval]

lemma slice_outer (x : Fin r → ℝ) (hx : x ≠ 0) :
    (x ⬝ᵥ x)⁻¹ • (outer x, (0 : ℝ)) ∈ slice r := by
  have hp := self_pos hx
  have hi (i) : (x i)^2 ≤ x ⬝ᵥ x := by
    rw [sq]
    exact single_le_sum (fun j (_ : j ∈ univ) => mul_self_nonneg (x j)) (mem_univ i)
  refine ⟨⟨⟨?_,by simp⟩,⟨?_,by simp⟩⟩,by simp,?_,fun y => ?_⟩
  · intro i j
    change -(1:ℝ) ≤ (x ⬝ᵥ x)⁻¹ * (x i*x j)
    rw [le_inv_mul_iff₀ hp]
    nlinarith [hi i,hi j,sq_nonneg (x i+x j)]
  · intro i j
    change (x ⬝ᵥ x)⁻¹ * (x i*x j) ≤ 1
    rw [inv_mul_le_iff₀ hp]
    nlinarith [hi i,hi j,sq_nonneg (x i-x j)]
  · simp only [tracePlus,outer,Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,
      smul_eq_mul,mul_zero,add_zero,← mul_sum]
    exact inv_mul_cancel₀ hp.ne'
  · rw [map_smul,smul_eq_mul,quadEval_outer]
    exact mul_nonneg (inv_pos.mpr hp).le (sq_nonneg _)

/-- A positive definite homogeneous quadratic form written as a linear
functional on outer products. -/
def Spherical (A : Frame ι r) : Prop :=
  ∃ H : (Fin r → Fin r → ℝ) →ₗ[ℝ] ℝ,
    (∀ x, x ≠ 0 → 0 < H (outer x)) ∧ ∀ i, H (outer (A i)) = 1

def rigid (A : Frame ι r) : Prop :=
  ∀ f : ι → ℝ, 0 ≤ ∑ i, f i →
    (∀ x, ∑ i, f i * ((A *ᵥ x) i)^2 ≤ 0) → f = 0

def augmented (A : Frame ι r) : (ι → ℝ) →ₗ[ℝ] Box r where
  toFun f := ∑ i, f i • (outer (A i),(-1 : ℝ))
  map_add' f g := by simp only [Pi.add_apply,add_smul,sum_add_distrib]
  map_smul' c f := by simp [smul_sum,mul_smul]

lemma separated {A : Frame ι r} (h : rigid A) :
    Disjoint (↑(augmented A).range : Set (Box r)) (slice r) := by
  rw [Set.disjoint_left]
  rintro _ ⟨f,rfl⟩ ⟨_,hs,ht,hp⟩
  have hz : -f = 0 := by
    apply h
    · simpa [augmented,Prod.snd_sum] using hs
    intro x
    have eq := hp x
    simp only [augmented,LinearMap.coe_mk,AddHom.coe_mk,map_sum,map_smul,smul_eq_mul,
      quadEval_outer] at eq
    simpa [mulVec,neg_mul] using eq
  rw [neg_eq_zero] at hz
  simp [hz,tracePlus] at ht

theorem spherical_of_rigid {A : Frame ι r} (h : rigid A) : Spherical A := by
  obtain ⟨F,a,b,ha,hab,hb⟩ := geometric_hahn_banach_closed_compact
    (augmented A).range.convex (augmented A).range.isClosed_of_finiteDimensional
    (slice_convex r) (slice_compact r) (separated h)
  have ha0 : 0 < a := by simpa using ha 0 (augmented A).range.zero_mem
  have hp := ha0.trans hab
  have hu : 0 < F (0,1) := hp.trans (hb _ (slice_one r))
  let G : (Fin r → Fin r → ℝ) →ₗ[ℝ] ℝ :=
    F.toLinearMap.comp (LinearMap.inl ℝ _ ℝ)
  refine ⟨(F (0,1))⁻¹ • G,fun x hx => ?_,fun i => ?_⟩
  · have hf := hp.trans (hb _ (slice_outer x hx))
    rw [map_smul,smul_eq_mul] at hf
    exact mul_pos (inv_pos.mpr hu) (pos_of_mul_pos_right hf (inv_pos.mpr (self_pos hx)).le)
  classical
  let v : Box r := (outer (A i),-1)
  have hm : v ∈ (augmented A).range :=
    ⟨fun j => if i = j then 1 else 0,by
      simp only [augmented,LinearMap.coe_mk,AddHom.coe_mk,ite_smul,zero_smul,one_smul,
        Fintype.sum_ite_eq]; rfl⟩
  have hz : F v = 0 := by
    by_contra hn
    have hh := ha _ ((augmented A).range.smul_mem (a / F v) hm)
    rw [map_smul,smul_eq_mul,div_mul_cancel₀ a hn] at hh
    exact (lt_irrefl a) hh
  have eq : G (outer (A i)) = F (0,1) := by
    change F (outer (A i),0) = _
    rw [← sub_eq_zero,← map_sub]
    simpa [v,Prod.mk_sub_mk] using hz
  change (F (0,1))⁻¹ * G (outer (A i)) = 1
  rw [eq,inv_mul_cancel₀ hu.ne']

end RA18
