module
public import RA18.SplitPeel
@[expose] public section
/-! A one-dimensional null space is preserved by the leaf operation. -/
open Matrix Finset
open scoped Classical
noncomputable section
namespace RA18.Cuts
open Contact Complete
variable {r : ℕ}
local notation "V" => (Fin r → ℝ)

def Sharp (F : V → ℝ) :=
  (∀ x, 0 ≤ F x) ∧ ∃ z, z ≠ 0 ∧ ∀ x, F x = 0 ↔ ∃ t : ℝ, x = t • z

lemma Sharp.transport {F G : V → ℝ} (h : Sharp F)
    (R : V →ₗ[ℝ] V) (hi : Function.Injective R) (he : ∀ x, G x = F (R x)) :
    Sharp G := by
  obtain ⟨z,hz,h0⟩ := h.2
  obtain ⟨a,ha⟩ := (LinearMap.injective_iff_surjective.mp hi) z
  refine ⟨fun x => (he x).symm ▸ h.1 _,a,fun e => hz ?_,fun x => ?_⟩
  · rw [← ha,e,map_zero]
  rw [he,h0]
  exact exists_congr fun t => by rw [← ha,← map_smul,hi.eq_iff]

lemma unit_sharp (a : V) (ha : a ⬝ᵥ a = 1) : Sharp (fun x => x ⬝ᵥ x - (a ⬝ᵥ x)^2) := by
  refine ⟨fun x => sub_nonneg.mpr (by simpa [ha] using Stable.cs a x),a,
    fun e => by simp [e] at ha,fun x => ?_⟩
  constructor
  · intro h
    refine ⟨a ⬝ᵥ x,sub_eq_zero.mp (dotProduct_self_eq_zero.mp ?_)⟩
    simp only [sub_dotProduct,dotProduct_sub,smul_dotProduct,dotProduct_smul,
      smul_eq_mul,ha,dotProduct_comm x a]
    linarith only [h]
  rintro ⟨t,rfl⟩
  simp only [smul_dotProduct,dotProduct_smul,smul_eq_mul,ha]
  ring

def adjust (a y : V) : V →ₗ[ℝ] V where
  toFun x := x - (((a+y) ⬝ᵥ x)/(1 + a ⬝ᵥ y)) • (a - (a ⬝ᵥ y) • y)
  map_add' x z := by rw [dotProduct_add,add_div,add_smul]; abel
  map_smul' t x := by
    simp only [RingHom.id_apply,dotProduct_smul,smul_eq_mul,smul_sub,smul_smul,mul_div_assoc,mul_assoc]

lemma adjust_injective {a y : Fin r → ℝ} (ha : a ⬝ᵥ a = 1) (hy : y ⬝ᵥ y = 1)
    (hp : a ⬝ᵥ y ≠ 0) (he : 1 + a ⬝ᵥ y ≠ 0) :
    Function.Injective (adjust a y) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  let p := a ⬝ᵥ y
  let t := ((a+y) ⬝ᵥ x)/(1+p)
  change x - t • (a - p • y) = 0 at hx
  have h0 := sub_eq_zero.mp hx
  have ht : t*(1+p) = (a+y) ⬝ᵥ x := div_mul_cancel₀ _ he
  have h1 : (a+y) ⬝ᵥ x = t*(1-p^2) := by
    rw [h0]
    unfold p
    simp only [add_dotProduct,dotProduct_sub,dotProduct_smul,smul_eq_mul,ha,hy,
      dotProduct_comm y a]
    ring
  have hz : t = 0 := by
    apply (mul_eq_zero.mp (show t*(p*(1+p)) = 0 by linarith only [h1,ht])).resolve_right
    exact mul_ne_zero hp he
  rw [h0,hz,zero_smul]

lemma adjust_sq {a y : Fin r → ℝ} (ha : a ⬝ᵥ a = 1) (hy : y ⬝ᵥ y = 1)
    (he : 1 + a ⬝ᵥ y ≠ 0) (x : V) :
    adjust a y x ⬝ᵥ adjust a y x = x ⬝ᵥ x + (y ⬝ᵥ x)^2 - (a ⬝ᵥ x)^2 := by
  simp only [adjust,LinearMap.coe_mk,AddHom.coe_mk,add_dotProduct,sub_dotProduct,
    dotProduct_sub,dotProduct_smul,smul_dotProduct,smul_eq_mul,ha,hy,
    dotProduct_comm x y,dotProduct_comm x a,dotProduct_comm y a]
  field_simp
  ring

lemma adjust_fix {a y u : Fin r → ℝ} (hu : a ⬝ᵥ u = (a ⬝ᵥ y)*(u ⬝ᵥ y)) (x : V) :
    u ⬝ᵥ adjust a y x = u ⬝ᵥ x := by
  simp [adjust,dotProduct_sub,dotProduct_smul,dotProduct_comm u a,hu]

lemma pivot {a y : Fin r → ℝ} (ha : a ⬝ᵥ a = 1) (hy : y ⬝ᵥ y = 1)
    (hp : a ⬝ᵥ y ≠ 0) :
    ∃ R : V →ₗ[ℝ] V, Function.Injective R ∧
      (∀ x, R x ⬝ᵥ R x = x ⬝ᵥ x + (y ⬝ᵥ x)^2 - (a ⬝ᵥ x)^2) ∧
      ∀ u, a ⬝ᵥ u = (a ⬝ᵥ y)*(u ⬝ᵥ y) → ∀ x, u ⬝ᵥ R x = u ⬝ᵥ x := by
  by_cases h : 1 + a ⬝ᵥ y ≠ 0
  · exact ⟨adjust a y,adjust_injective ha hy hp h,adjust_sq ha hy h,fun _ => adjust_fix⟩
  have he : 1 + a ⬝ᵥ (-y) ≠ 0 := by rw [dotProduct_neg];linarith only [not_ne_iff.mp h]
  have hu : (-y) ⬝ᵥ (-y) = 1 := by simpa using hy
  refine ⟨adjust a (-y),adjust_injective ha hu (by simpa using hp) he,?_,?_⟩
  · simpa using adjust_sq ha hu he
  intro u h
  exact adjust_fix (by simpa using h)

end RA18.Cuts
