module
public import Mathlib
public import FR11.General

/-! # A compact criterion via balanced pairs over both fields -/

@[expose] public section
noncomputable section
open Matrix Set
open scoped ComplexOrder
namespace FR11.Integral

variable {𝕜 : Type*} [RCLike 𝕜] {d m : ℕ}

def Balanced (x y : Fin d → 𝕜) : Prop := star x ⬝ᵥ y = star y ⬝ᵥ x

theorem balance (x y : Fin d → 𝕜) : ∃ c : 𝕜, ‖c‖ = 1 ∧ Balanced x (c • y) := by
  let z := star x ⬝ᵥ y
  by_cases hz : z = 0
  · refine ⟨1,norm_one,?_⟩
    unfold z at hz
    rw [one_smul,Balanced,Matrix.star_dotProduct y x,hz,star_zero]
  let c := star z / (‖z‖ : 𝕜)
  have hn : ‖c‖ = 1 := by
    unfold c
    rw [norm_div,norm_star,RCLike.norm_ofReal,
      abs_of_nonneg (norm_nonneg _),div_self (norm_ne_zero_iff.mpr hz)]
  refine ⟨c,hn,?_⟩
  rw [Balanced,Matrix.star_dotProduct (c • y) x,dotProduct_smul,smul_eq_mul]
  change c * z = star (c * z)
  have hr : c * z = (‖z‖ : 𝕜) := by
    unfold c
    rw [div_mul_eq_mul_div,mul_comm (star z),
      RCLike.star_def,RCLike.mul_conj,sq,mul_div_cancel_right₀ _ (RCLike.ofReal_ne_zero.mpr
        (norm_ne_zero_iff.mpr hz))]
  rw [hr,RCLike.star_def,RCLike.conj_ofReal]

theorem quad_phase (A : Family 𝕜 d m) (x : Fin d → 𝕜) (c : 𝕜) (hc : ‖c‖ = 1) :
    quad A (c • x) = quad A x := by
  rw [← linearMeasurement_lift,← linearMeasurement_lift,
    (lift_eq_iff_phase.mpr (show Phase x (c • x) from ⟨c,hc,rfl⟩))]

theorem polar (A : Family 𝕜 d m) (x y : Fin d → 𝕜) :
    quad A (x+y) = quad A (x-y) ↔
      ∀ j, star x ⬝ᵥ (A j *ᵥ y) + star y ⬝ᵥ (A j *ᵥ x) = 0 := by
  rw [funext_iff]
  apply forall_congr'
  intro j
  simp only [quad, star_add, star_sub, mulVec_add, mulVec_sub, add_dotProduct,
    sub_dotProduct, dotProduct_add,dotProduct_sub]
  constructor
  · intro h
    linear_combination h / 2
  · intro h
    linear_combination 2*h

theorem balanced_phase {x y : Fin d → 𝕜} (hb : Balanced x y)
    (hp : Phase (x+y) (x-y)) : x = 0 ∨ y = 0 := by
  by_cases hx : x = 0
  · exact .inl hx
  right
  unfold Balanced at hb
  have hn := congrArg Matrix.trace (lift_eq_iff_phase.mpr hp)
  simp only [lift, trace_vecMulVec] at hn
  rw [dotProduct_comm (x + y), dotProduct_comm (x - y)] at hn
  simp only [star_add, star_sub, add_dotProduct, sub_dotProduct, dotProduct_add,
    dotProduct_sub] at hn
  have hxy : star x ⬝ᵥ y = 0 := by linear_combination hn/4 + hb/2
  obtain ⟨c, _, hc⟩ := hp
  have hh := congrArg (fun z => star x ⬝ᵥ z) hc
  simp only [dotProduct_sub, dotProduct_smul, dotProduct_add, hxy, sub_zero, add_zero,
    smul_eq_mul] at hh
  have hc1 : c = 1 := mul_right_cancel₀ (show star x ⬝ᵥ x ≠ 0 from
    mt dotProduct_star_self_eq_zero.mp hx) (hh.symm.trans (one_mul _).symm)
  rw [hc1, one_smul] at hc
  funext i
  have hci := congrFun hc i
  simp only [Pi.sub_apply, Pi.add_apply] at hci
  change y i = 0
  linear_combination -hci / 2

theorem test (A : Family 𝕜 d m) :
    Retrieves A ↔ ∀ x y : Fin d → 𝕜, Balanced x y →
      (∀ j, star x ⬝ᵥ (A j *ᵥ y) + star y ⬝ᵥ (A j *ᵥ x) = 0) → x = 0 ∨ y = 0 := by
  refine ⟨fun hr x y hb h => balanced_phase hb (hr _ _ ((polar _ _ _).mpr h)), ?_⟩
  intro h x y he
  obtain ⟨c,hc,hb⟩ := balance x y
  let z := c • y
  have hz : quad A x = quad A z := he.trans (quad_phase A y c hc).symm
  have hs : Balanced (x+z) (x-z) := by
    change Balanced x z at hb
    unfold Balanced at *
    simp only [star_add,star_sub,add_dotProduct,sub_dotProduct,dotProduct_add,
      dotProduct_sub,hb]
    ring
  have ht : ∀ j, star (x+z) ⬝ᵥ (A j *ᵥ (x-z)) + star (x-z) ⬝ᵥ (A j *ᵥ (x+z)) = 0 := by
    intro j
    have he' := congrFun hz j
    simp only [quad, star_add, star_sub, mulVec_add, mulVec_sub, add_dotProduct,
      sub_dotProduct, dotProduct_add,dotProduct_sub] at he' ⊢
    linear_combination 2 * he'
  apply lift_eq_iff_phase.mp
  have hzy : lift y = lift z := lift_eq_iff_phase.mpr ⟨c,hc,rfl⟩
  rw [hzy]
  rcases h _ _ hs ht with hp|hp
  · exact lift_eq_iff_phase.mpr ⟨-1,by simp,by rw [neg_one_smul]; exact eq_neg_of_add_eq_zero_right hp⟩
  · rw [sub_eq_zero.mp hp]

end FR11.Integral
