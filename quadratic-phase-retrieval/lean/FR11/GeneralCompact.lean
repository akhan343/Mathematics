module

public import FR11.GeneralDeficit
public import Mathlib.Analysis.Matrix.Normed

/-!
# Attainment, compactness and positivity of the normalized minimax problem

The maximization uses a contraction on the whole real symmetric matrix
space. Every retrieving family can be scaled to this normalization.
-/

@[expose] public section
noncomputable section

open Matrix
open scoped Matrix.Norms.Elementwise RealInnerProductSpace

namespace FR11.RealStability

variable {d m : ℕ} {A : Family ℝ d m}

def objective (A : Family ℝ d m) (u v : Fin d → ℝ) :=
  ∑ j, (u ⬝ᵥ (A j *ᵥ v)) ^ 2

theorem objective_pos (hn : Nonsingular A) {u v : Fin d → ℝ} (hu : u ≠ 0) (hv : v ≠ 0) :
    0 < objective A u v := by
  refine lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => sq_nonneg _) ?_
  intro he
  have hh := (Finset.sum_eq_zero_iff_of_nonneg (s := Finset.univ) (f := fun j =>
    (u ⬝ᵥ (A j *ᵥ v)) ^ 2) (fun _ _ => sq_nonneg _)).mp he.symm
  exact (hn u v (fun j => sq_eq_zero_iff.mp (hh j (Finset.mem_univ _)))).elim hu hv

theorem objective_smul (A : Family ℝ d m) (u v : Fin d → ℝ) (s t : ℝ) :
    objective A (s • u) (t • v) = s^2 * t^2 * objective A u v := by
  simp only [objective,mulVec_smul,smul_dotProduct,dotProduct_smul,
    smul_eq_mul,mul_pow,← Finset.mul_sum,mul_assoc]
  ring

theorem dot_norm (u : Fin d → ℝ) :
    u ⬝ᵥ u = ‖(WithLp.toLp 2 u : EuclideanSpace ℝ (Fin d))‖^2 := by
  rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]
  simp

theorem dot_pos {u : Fin d → ℝ} (hu : u ≠ 0) : 0 < u ⬝ᵥ u := by
  rw [dot_norm]
  exact sq_pos_of_pos (norm_pos_iff.mpr (mt (WithLp.toLp_eq_zero 2).mp hu))

theorem bilinear_unit {g : ℝ} : BilinearGain A g ↔
    ∀ u v : Fin d → ℝ, u ⬝ᵥ u = 1 → v ⬝ᵥ v = 1 → g ≤ objective A u v := by
  constructor
  · intro h u v hu hv
    simpa only [hu,hv,mul_one,objective] using h u v
  intro h u v
  by_cases hu : u = 0
  · simp [hu]
  by_cases hv : v = 0
  · simp [hv]
  let a := Real.sqrt (u ⬝ᵥ u)
  let b := Real.sqrt (v ⬝ᵥ v)
  have ha : 0 < a := Real.sqrt_pos.mpr (dot_pos hu)
  have hb : 0 < b := Real.sqrt_pos.mpr (dot_pos hv)
  have ha' : a^2 = u ⬝ᵥ u := Real.sq_sqrt (dot_pos hu).le
  have hb' : b^2 = v ⬝ᵥ v := Real.sq_sqrt (dot_pos hv).le
  have hu' : (a⁻¹ • u) ⬝ᵥ (a⁻¹ • u) = 1 := by
    rw [smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,← ha']
    field_simp
  have hv' : (b⁻¹ • v) ⬝ᵥ (b⁻¹ • v) = 1 := by
    rw [smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,← hb']
    field_simp
  have he := h _ _ hu' hv'
  rw [objective_smul,inv_pow,inv_pow,← mul_inv,inv_mul_eq_div] at he
  change g * (u ⬝ᵥ u) * (v ⬝ᵥ v) ≤ objective A u v
  rw [← ha',← hb',mul_assoc]
  exact (le_div_iff₀ (by positivity)).mp he

/-- The infimum over pairs of unit vectors is achieved. -/
theorem minimum_exists (hd : 0 < d) (A : Family ℝ d m) :
    ∃ u v : Fin d → ℝ, u ⬝ᵥ u = 1 ∧ v ⬝ᵥ v = 1 ∧
      BilinearGain A (objective A u v) := by
  let E := EuclideanSpace ℝ (Fin d)
  let S := Metric.sphere (0 : E) 1
  have hs : IsCompact S := isCompact_sphere _ _
  have hn : S.Nonempty := by
    refine ⟨PiLp.single 2 ⟨0,hd⟩ (1:ℝ),?_⟩
    rw [Metric.mem_sphere,dist_zero_right,PiLp.norm_single,norm_one]
  let F : E × E → ℝ := fun z => objective A z.1.ofLp z.2.ofLp
  have hc : Continuous F := by
    have ho : Continuous (fun z : E => z.ofLp) := PiLp.continuous_ofLp 2 _
    apply continuous_finsetSum
    intro j _
    exact ((ho.comp continuous_fst).dotProduct
      (continuous_const.matrix_mulVec (ho.comp continuous_snd))).pow 2
  obtain ⟨z,⟨hu,hv⟩,he⟩ := (hs.prod hs).exists_isMinOn (hn.prod hn) hc.continuousOn
  have h1 (u : E) : u ∈ S ↔ u.ofLp ⬝ᵥ u.ofLp = 1 := by
    rw [Metric.mem_sphere,dist_zero_right,dot_norm,WithLp.toLp_ofLp]
    exact ⟨fun h => by simp [h],fun h => by nlinarith [norm_nonneg u]⟩
  refine ⟨_,_,(h1 _).mp hu,(h1 _).mp hv,bilinear_unit.mpr ?_⟩
  intro u v hu' hv'
  exact he (a := (WithLp.toLp 2 u,WithLp.toLp 2 v)) ⟨(h1 _).mpr hu',(h1 _).mpr hv'⟩

theorem positive_margin (hd : 0 < d) (hn : Nonsingular A) :
    ∃ g : ℝ, 0 < g ∧ BilinearGain A g := by
  obtain ⟨u,v,hu,hv,hg⟩ := minimum_exists hd A
  exact ⟨objective A u v,objective_pos hn (by intro h; simp [h] at hu)
    (by intro h; simp [h] at hv),hg⟩

theorem bilinear_nonsingular {g : ℝ} (hg : 0 < g) (hs : BilinearGain A g) : Nonsingular A := by
  intro u v h
  by_contra! hn
  have he := hs u v
  simp only [h,zero_pow (by decide : 2 ≠ 0),Finset.sum_const_zero] at he
  exact not_lt.mpr he (mul_pos (mul_pos hg (dot_pos hn.1)) (dot_pos hn.2))

end FR11.RealStability
