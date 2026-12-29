module
public import FR11.IntegralPositive

/-! # A finite, complete integer test for a real measurement family -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace FR11.Grid
open Certificate
variable {d m n : ℕ}

abbrev Lattice (d : ℕ) := Fin d → ℤ

def onCube (n : ℕ) (u : Lattice d) : Prop :=
  (∀ i, |u i| ≤ (n : ℤ)) ∧ ∃ i, |u i| = (n : ℤ)

def embed (u : Lattice d) : Vec d := fun i => (u i : ℝ)

def mass (A : Tables d m) (a : Fin m) : ℤ :=
  ∑ i, ∑ j, |A a i j|

def value (A : Tables d m) (u v : Lattice d) (a : Fin m) : ℤ :=
  ∑ i, ∑ j, u i * A a i j * v j

def Passes (A : Tables d m) (n : ℕ) : Prop :=
  ∀ u v, onCube n u → onCube n v →
    ∃ a, (2 : ℤ) * n * mass A a < |value A u v a|

theorem coord (x : Vec d) (i : Fin d) : |x i| ≤ ‖x‖ := by
  simpa only [Real.norm_eq_abs] using norm_le_pi_norm x i

theorem edge (x : Vec d) (hx : x ≠ 0) : ∃ i, |x i| = ‖x‖ := by
  by_contra! h
  exact lt_irrefl ‖x‖ ((pi_norm_lt_iff (norm_pos_iff.mpr hx)).mpr fun i =>
    (Real.norm_eq_abs _).trans_lt (lt_of_le_of_ne (coord x i) (h i)))

theorem norm_embed {u : Lattice d} (hu : onCube n u) : ‖embed u‖ = (n : ℝ) := by
  refine le_antisymm ((pi_norm_le_iff_of_nonneg (by positivity : (0 : ℝ) ≤ n)).mpr ?_) ?_
  · intro i
    rw [Real.norm_eq_abs,embed]
    exact_mod_cast hu.1 i
  · obtain ⟨i,hi⟩ := hu.2
    have he : |embed u i| = (n : ℝ) := by unfold embed; exact_mod_cast hi
    exact he.symm.trans_le (coord _ _)

theorem rounded (hn : 0 < n) {x : Vec d} (hx : ‖x‖ = (n : ℝ)) :
    ∃ u : Lattice d, onCube n u ∧ ∀ i, |embed u i - x i| ≤ 1 := by
  have hx0 : x ≠ 0 := norm_pos_iff.mp (hx.symm ▸ (by exact_mod_cast hn : (0 : ℝ) < n))
  refine ⟨fun i => ⌊x i⌋,⟨fun i => ?_,?_⟩,fun i => ?_⟩
  · obtain ⟨h1,h2⟩ := abs_le.mp ((coord x i).trans hx.le)
    rw [abs_le]
    exact ⟨Int.le_floor.mpr (by push_cast; exact h1),
      Int.floor_le_floor h2 |>.trans (by simp)⟩
  · obtain ⟨i,hi⟩ := edge _ hx0
    rw [hx] at hi
    refine ⟨i,?_⟩
    rcases (abs_eq (by positivity : (0 : ℝ) ≤ n)).mp hi with h|h
    · simp [h]
    · dsimp only
      rw [h,← Int.cast_natCast (R := ℝ),← Int.cast_neg,Int.floor_intCast]
      simp
  · simp only [embed]
    rw [abs_le]
    constructor <;> linarith [Int.floor_le (x i), Int.lt_floor_add_one (x i)]

theorem diff (A : Tables d m) (a : Fin m) {x y : Vec d} {u v : Lattice d}
    (hy : ‖y‖ = (n : ℝ)) (hu : onCube n u)
    (he : ∀ i, |embed u i - x i| ≤ 1) (hf : ∀ i, |embed v i - y i| ≤ 1) :
    |(value A u v a : ℝ) - x ⬝ᵥ (toFamily A a *ᵥ y)| ≤ 2 * n * (mass A a : ℝ) := by
  simp only [value,mass,dotProduct,mulVec,toFamily,of_apply,Int.cast_sum,Int.cast_mul,
    Int.cast_abs,mul_sum,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ =>
    (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_))
  let t : ℝ := A a i j
  change |embed u i * t * embed v j - x i * (t * y j)| ≤ 2 * n * |t|
  have hi : |embed u i| ≤ (n : ℝ) := (coord _ _).trans (norm_embed hu).le
  have hj : |y j| ≤ (n : ℝ) := (coord _ _).trans hy.le
  rw [show embed u i * t * embed v j - x i * (t * y j) =
    embed u i * t * (embed v j - y j) + (embed u i - x i) * t * y j by ring]
  refine (abs_add_le _ _).trans ?_
  simp only [abs_mul]
  calc
    _ ≤ (n : ℝ) * |t| * 1 + 1 * |t| * n := by gcongr; exact hf j; exact he i
    _ = _ := by ring

theorem Passes.separated {A : Tables d m} (h : Passes A n) (hn : 0 < n)
    (x y : Vec d) (hx : ‖x‖ = (n : ℝ)) (hy : ‖y‖ = (n : ℝ)) :
    ∃ a, 1 ≤ |x ⬝ᵥ (toFamily A a *ᵥ y)| := by
  obtain ⟨u,hu,he⟩ := rounded hn hx
  obtain ⟨v,hv,hf⟩ := rounded hn hy
  obtain ⟨a,ha⟩ := h u v hu hv
  refine ⟨a,?_⟩
  have hp : 2 * (n : ℝ) * (mass A a : ℝ) + 1 ≤ |(value A u v a : ℝ)| := by
    exact_mod_cast (show 2 * (n : ℤ) * mass A a + 1 ≤ |value A u v a| from ha)
  have hq := diff A a hy hu he hf
  have hr := abs_sub_abs_le_abs_sub (value A u v a : ℝ) (x ⬝ᵥ (toFamily A a *ᵥ y))
  linarith

theorem Passes.margin {A : Tables d m} (h : Passes A n) (hn : 0 < n)
    {x y : Vec d} (hx : x ≠ 0) (hy : y ≠ 0) :
    ∃ a, ‖x‖ * ‖y‖ ≤ (n : ℝ)^2 * |x ⬝ᵥ (toFamily A a *ᵥ y)| := by
  have px := norm_pos_iff.mpr hx
  have py := norm_pos_iff.mpr hy
  have hs (u : Vec d) (hu : 0 < ‖u‖) :
      ‖((n : ℝ)/‖u‖) • u‖ = n := by
    rw [norm_smul,Real.norm_eq_abs, abs_of_pos (by positivity),div_mul_cancel₀ _ hu.ne']
  obtain ⟨a,ha⟩ := h.separated hn _ _ (hs x px) (hs y py)
  refine ⟨a,?_⟩
  rw [mulVec_smul,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,
    abs_mul,abs_mul,abs_of_pos (by positivity : (0 : ℝ) < n/‖x‖),
    abs_of_pos (by positivity : (0 : ℝ) < n/‖y‖)] at ha
  field_simp at ha
  linarith

end FR11.Grid
