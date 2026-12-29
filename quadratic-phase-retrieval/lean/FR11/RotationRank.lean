module
public import FR11.FanRows
public import FR11.GeneralThree
public import FR11.GeneralOdd
public import FR11.HopfPlane

/-!
# Infinitesimal rotation symmetry and rank obstructions

A nontrivial input rotation commuting with the measurements, up to
an arbitrary output change of coordinates, costs at least twelve rows
in dimension seven. The first step records two rank inequalities.
-/

@[expose] public section
noncomputable section
namespace FR11.Rotation
open Fan Matrix Module

variable {m : ℕ} {A : Family ℝ 7 m}

def B (A : Family ℝ 7 m) : Vec 7 →ₗ[ℝ] Vec 7 →ₗ[ℝ] Vec m :=
  LinearMap.mk₂ ℝ (outputs A)
    (by intros; funext; exact add_dotProduct _ _ _)
    (by intros; funext; exact smul_dotProduct _ _ _)
    (by intros; funext; simp [outputs,mulVec_add,dotProduct_add])
    (by intros; funext; simp [outputs,mulVec_smul,dotProduct_smul])

theorem comm (hs : ∀ j, (A j).IsHermitian) (x y : Vec 7) : B A x y = B A y x :=
  funext fun i => bilinear_symm (hs i) x y

theorem nonzero (hs : ∀ j, (A j).IsHermitian) (hr : Retrieves A)
    {x y : Vec 7} (hx : x ≠ 0) (hy : y ≠ 0) : B A x y ≠ 0 :=
  fun h => ((retrieves_iff_nonsingular hs).mp hr x y (fun j => congrFun h j)).elim hx hy

theorem compress {m n : ℕ} {U : Submodule ℝ (Vec m)} (hU : finrank ℝ U ≤ n) :
    ∃ f : Vec m →ₗ[ℝ] Vec n, ∀ x ∈ U, f x = 0 → x = 0 := by
  have hdim : finrank ℝ U ≤ finrank ℝ (Vec n) := by simpa [Vec] using hU
  obtain ⟨j,hj⟩ := finrank_le_iff_exists_linearMap.mp hdim
  obtain ⟨g,hg⟩ := LinearMap.exists_extend j
  refine ⟨g,?_⟩
  intro x hx he
  have hz : j ⟨x,hx⟩ = 0 := by rw [← hg]; exact he
  exact congrArg Subtype.val (hj (hz.trans (map_zero j).symm))

theorem rectangle_eight (hs : ∀ j, (A j).IsHermitian) (hr : Retrieves A)
    {U : Submodule ℝ (Vec 7)} (hu : 1 < finrank ℝ U)
    {W : Submodule ℝ (Vec m)} (hw : ∀ x, ∀ y ∈ U, B A x y ∈ W) :
    8 ≤ finrank ℝ W := by
  by_contra! h
  obtain ⟨g,hg⟩ := compress (show finrank ℝ W ≤ 7 from by omega)
  let C := combine A g
  let f : U → ℝ := fun y => (pencil C y.val).det
  have hc : Continuous f := by
    apply Continuous.matrix_det
    apply continuous_matrix
    intro j i
    exact (continuous_apply i).comp
      ((continuous_const (y := C j)).matrix_mulVec continuous_subtypeVal)
  have ho (y : U) : f (-y) = -f y := by
    have he : pencil C (-y.val) = -pencil C y.val := by
      ext j i
      simp [pencil,mulVec_neg]
    change (pencil C (-y.val)).det = _
    rw [he,det_neg,Fintype.card_fin]
    norm_num [f]
  obtain ⟨y,hy,he⟩ := Three.odd_zero hu hc ho
  have hi : Function.Injective (pencil C y.val).mulVecLin := by
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    intro x hx
    by_contra hn
    apply nonzero hs hr hn (show y.val ≠ 0 from fun h => hy (Subtype.ext h))
    apply hg _ (hw x _ y.property)
    funext i
    change g (outputs A x y.val) i = 0
    rw [← combine_apply A hs g,dotProduct_comm]
    exact congrFun hx i
  exact ((isUnit_iff_isUnit_det _).mp (mulVec_injective_iff_isUnit.mp hi)).ne_zero he

/-- Eigenspace of the square with eigenvalue minus a. -/
def mode {n : ℕ} (T : Module.End ℝ (Vec n)) (a : ℝ) : Submodule ℝ (Vec n) :=
  (T.comp T + a • LinearMap.id).ker

variable {n : ℕ} {T : Module.End ℝ (Vec n)} {a : ℝ}

theorem mem {x : Vec n} : x ∈ mode T a ↔ T (T x) = (-a) • x := by
  simp only [mode,LinearMap.mem_ker,LinearMap.add_apply,LinearMap.comp_apply,
    LinearMap.smul_apply,LinearMap.id_apply,neg_smul,eq_neg_iff_add_eq_zero]

theorem stable (x : Vec n) (hx : x ∈ mode T a) : T x ∈ mode T a := by
  rw [mem,mem.mp hx,map_smul]

theorem even_mode (T : Module.End ℝ (Vec n)) {a : ℝ} (ha : 0 < a) :
    Even (finrank ℝ (mode T a)) := by
  let F := T.restrict (stable (T := T) (a := a))
  have he : F.comp F = (-a) • LinearMap.id := by
    apply LinearMap.ext
    intro x
    exact Subtype.ext (mem.mp x.property)
  have hh := congrArg LinearMap.det he
  rw [LinearMap.det_comp,LinearMap.det_smul,LinearMap.det_id,mul_one] at hh
  rcases Nat.even_or_odd (finrank ℝ (mode T a)) with h|h
  · exact h
  exfalso
  rw [h.neg_pow] at hh
  exact (neg_neg_of_pos (pow_pos ha _)).not_ge (hh ▸ mul_self_nonneg _)

theorem two_of_mem (ha : 0 < a) {x : Vec n} (hx : x ∈ mode T a) (hne : x ≠ 0) :
    2 ≤ finrank ℝ (mode T a) := by
  have h : 0 < finrank ℝ (mode T a) :=
    finrank_pos_iff.mpr ⟨⟨⟨x,hx⟩,0,fun he => hne (congrArg Subtype.val he)⟩⟩
  obtain ⟨_,hh⟩ := even_mode T ha
  omega

#print axioms rectangle_eight
#print axioms even_mode

end FR11.Rotation
