module
public import RA18.AngleBalance
@[expose] public section

/-! Existence of a circle test and upper bounds on projected
quadratic forms in the orthogonal complement. -/
noncomputable section
open Matrix Finset Complex
namespace RA18.Angle.Circle
variable {ι : Type*} [Fintype ι] {x y : ι → ℝ} {N : Matrix ι ι ℝ} {L : ℝ}

theorem circle_test (h : Data x y N) (g : ι → ℝ)
    (hn : ∀ i, 0 ≤ g i) (hg : ∀ i, g i ≤ plane x y i i) (hH : 1 ≤ ∑ i, g i) :
    ∃ f : ι → ℂ, (∀ i, normSq (f i) = 1) ∧
      1 + normSq (mean g f) ≤ energy (plane x y) f := by
  obtain ⟨w,z,hz⟩ := angles h
  by_cases hm : ∀ a : ℂ, normSq a = 1 → 2*mass g z a < ∑ i, g i
  · obtain ⟨a,ha,he⟩ := balance g hn z hz.unit hm
    refine ⟨fun i => transform a (z i),fun i => transform_unit ha (hz.unit i),?_⟩
    rw [he,map_zero,transformed hz (fun i => transform_mob ha (hz.unit i))]
    exact add_le_add (le_refl _) (normSq_nonneg _)
  push Not at hm
  obtain ⟨a,ha,hm⟩ := hm
  refine ⟨edge z a,?_,edge_energy hz hg hH a ha hm⟩
  intro i
  unfold edge
  split <;> simp [ha]

theorem perpendicular (h : Data x y N)
    (hL : ∀ v, v ⬝ᵥ N *ᵥ v ≤ L * (v ⬝ᵥ v)) (u : ι → ℝ) :
    u ⬝ᵥ N *ᵥ u ≤ L * (u ⬝ᵥ u - (x ⬝ᵥ u)^2 - (y ⬝ᵥ u)^2) := by
  let v := u - (x ⬝ᵥ u) • x - (y ⬝ᵥ u) • y
  have hv : N *ᵥ v = N *ᵥ u := by
    rw [show v = _ from rfl,mulVec_sub,mulVec_sub,mulVec_smul,mulVec_smul,
      h.kill_x,h.kill_y,smul_zero,smul_zero,sub_zero,sub_zero]
  have hs : Nᵀ = N := by ext i j : 1; exact symm_entry h.neg i j
  have hx : x ⬝ᵥ N *ᵥ u = 0 := by
    rw [dotProduct_mulVec,← hs,vecMul_transpose,h.kill_x,zero_dotProduct]
  have hy : y ⬝ᵥ N *ᵥ u = 0 := by
    rw [dotProduct_mulVec,← hs,vecMul_transpose,h.kill_y,zero_dotProduct]
  have hh : v ⬝ᵥ v = u ⬝ᵥ u - (x ⬝ᵥ u)^2 - (y ⬝ᵥ u)^2 := by
    simp only [v,sub_dotProduct,dotProduct_sub,smul_dotProduct,dotProduct_smul,
      smul_eq_mul,h.x_norm,h.y_norm,h.ortho,dotProduct_comm y x,
      dotProduct_comm u x,dotProduct_comm u y]
    ring
  have he := hL v
  rw [hv,hh] at he
  simp only [v,sub_dotProduct,smul_dotProduct,hx,hy,smul_eq_mul,mul_zero,sub_zero] at he
  exact he

theorem projected (h : Data x y N)
    (hL : ∀ v, v ⬝ᵥ N *ᵥ v ≤ L * (v ⬝ᵥ v)) (u w : ι → ℝ) :
    (∑ i, ∑ j, w i * w j * (u i * u j) * N i j) ≤ L *
      ((∑ i, w i ^ 2 * (u i * u i)) -
       ∑ i, ∑ j, w i * w j * (u i * u j) * plane x y i j) := by
  have hv := perpendicular h hL (fun i => w i*u i)
  have he : (∑ i, ∑ j, w i*w j*(u i*u j)*N i j) =
      (fun i => w i*u i) ⬝ᵥ N *ᵥ (fun i => w i*u i) := by
    simp only [dotProduct,mulVec,Finset.mul_sum]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  rw [he]
  refine hv.trans_eq ?_
  rw [sub_sub]
  simp only [dotProduct,sq,Finset.sum_mul,Finset.mul_sum,← Finset.sum_add_distrib]
  congr 2
  · exact sum_congr rfl fun i _ => by ring
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [plane_apply]; ring

#print axioms circle_test
#print axioms projected
end RA18.Angle.Circle
