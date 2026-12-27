module
public import RA18.FlagVarFinite
@[expose] public section

/-! Variance collapse forces the normalized first moment to vanish. -/
noncomputable section
open Filter Topology Matrix
namespace RA18.Volume.FlagVar

theorem nonconcentration (n r : ℕ → ℕ) (A : ∀ j, Frame (Fin (n j)) (r j))
    (ha : ∀ j, (A j)ᵀ * A j = 1) (hr : Tendsto r atTop atTop)
    (hm : Tendsto (fun j => n j-r j) atTop atTop)
    (hv : Tendsto (fun j => C (A j) 2 - C (A j) 1 ^ 2) atTop (𝓝 0)) :
    Tendsto (fun j => C (A j) 1) atTop (𝓝 0) := by
  have h₁ : Tendsto (fun j => (r j:ℝ)⁻¹) atTop (𝓝 0) :=
    ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hr).inv_tendsto_atTop
  have h₂ : Tendsto (fun j => ((n j-r j:ℕ):ℝ)⁻¹) atTop (𝓝 0) :=
    ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hm).inv_tendsto_atTop
  have he := (hv.add ((h₁.add h₂).const_mul 3)).const_mul loss
  simp only [add_zero,mul_zero] at he
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [hr.eventually (eventually_ge_atTop 20),
    hm.eventually (eventually_ge_atTop 20),
    he.eventually_lt_const (pow_pos hε 42)] with j hj hk hl
  have hb : r j + 20 ≤ Fintype.card (Fin (n j)) := by
    rw [Fintype.card_fin]; omega
  have hu := finite_variance (A j) (ha j) hj hb
  rw [rho_eq hj hb,Fintype.card_fin,sub_le_iff_le_add,div_le_iff₀ loss_pos,mul_comm _ loss] at hu
  rw [Real.dist_eq,sub_zero]
  by_contra! h
  have hp := pow_le_pow_left₀ hε.le h 42
  rw [Even.pow_abs (by decide : Even 42)] at hp
  exact (hp.trans hu).not_gt hl

#print axioms finite_variance
#print axioms nonconcentration
end RA18.Volume.FlagVar
