module

public import FR11.GeneralRealSpace

/-!
# Equality in the traceless kernel bound for real symmetric families
-/

@[expose] public section
noncomputable section

open Matrix

namespace FR11.RealStability

open Stability (Extremes extrema pick pick_square pick_inner)

variable {d m : ℕ}

def rotate (U : unitaryGroup (Fin d) ℝ) (f : Fin d → ℝ) : Mat d :=
  Unitary.conjStarAlgAut ℝ _ U (diagonal f)

theorem spectral (X : Mat d) (h : X.IsHermitian) :
    X = rotate h.eigenvectorUnitary h.eigenvalues := h.spectral_theorem

theorem rotate_trace (U : unitaryGroup (Fin d) ℝ) (f g : Fin d → ℝ) :
    trace (rotate U f * rotate U g) = ∑ i, f i * g i := by
  rw [rotate,rotate,← map_mul,diagonal_mul_diagonal,Unitary.conjStarAlgAut_apply,
    trace_mul_cycle,Unitary.coe_star_mul_self,one_mul,trace_diagonal]

theorem pick_cone (U : unitaryGroup (Fin d) ℝ) (f : Fin d → ℝ)
    {i j : Fin d} (hs : f i * f j ≤ 0) :
    rotate U (pick f i j) ∈ differenceCone ℝ d := by
  have hd : diagonal (pick f i j) =
      Matrix.single i i (f i) + Matrix.single j j (f j) := by
    rw [← diagonal_single, ← diagonal_single, diagonal_add]
    rfl
  obtain ⟨u,v,he⟩ := Three.two_entries (𝕜 := ℝ) i j hs
  rw [rotate, hd.trans he, Unitary.conjStarAlgAut_apply, mul_sub, sub_mul]
  refine ⟨U *ᵥ u, U *ᵥ v, ?_⟩
  simp only [lift, mul_vecMulVec, vecMulVec_mul, star_eq_conjTranspose, star_mulVec]

theorem frob_sub (X H : Mat d) (t : ℝ) :
    frob (X - t • H) = frob X - 2*t*trace (X * H) + t^2 * frob H := by
  simp only [frob,sub_mul,mul_sub,Matrix.smul_mul,Matrix.mul_smul,
    trace_sub,trace_smul,smul_eq_mul,trace_mul_comm H X]
  ring

theorem energy_sub {A : Family ℝ d m} {X : Mat d} (hk : linearMeasurement A X = 0)
    (H : Mat d) (t : ℝ) : energy A (X - t • H) = t^2 * energy A H := by
  unfold energy
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  have hj : trace (A j * X) = 0 := congrFun hk j
  rw [mul_sub,Matrix.mul_smul,trace_sub,hj,zero_sub,trace_smul,smul_eq_mul,neg_sq,mul_pow]

theorem kernel_constraint {A : Family ℝ d m} {X : Mat d} (hx : X.IsHermitian)
    (hk : linearMeasurement A X = 0) (hc : Contractive A)
    {c : ℝ} (hs : Stable A c) {i j : Fin d} (he : Extremes hx.eigenvalues i j) (t : ℝ) :
    (t^2*c + 2*t - t^2) * (hx.eigenvalues i ^ 2 + hx.eigenvalues j ^ 2) ≤
      ∑ k, hx.eigenvalues k * hx.eigenvalues k := by
  let f := hx.eigenvalues
  let U := hx.eigenvectorUnitary
  let H := rotate U (pick f i j)
  have hX : X = rotate U f := spectral X hx
  have hcone : H ∈ differenceCone ℝ d :=
    pick_cone U f (mul_nonpos_of_nonneg_of_nonpos he.pos.le he.neg.le)
  have hh := differenceCone_hermitian hcone
  have h1 : frob H = f i ^ 2 + f j ^ 2 := by
    rw [frob,rotate_trace,pick_square f he.ne]
  have h2 : trace (X * H) = f i ^ 2 + f j ^ 2 := by
    rw [hX,rotate_trace,pick_inner]
  have h3 : frob X = ∑ k, f k * f k := by
    rw [frob,hX,rotate_trace]
  have h4 := hc (X - t • H) (hx.sub (hh.smul (IsSelfAdjoint.all _)))
  rw [energy_sub hk,frob_sub,h1,h2,h3] at h4
  have h5 := mul_le_mul_of_nonneg_left (hs H hcone) (sq_nonneg t)
  rw [h1] at h5
  change (t^2*c + 2*t - t^2) * (f i ^ 2 + f j ^ 2) ≤ ∑ k, f k * f k
  linear_combination h4 + h5

theorem scalar_square {A : Family ℝ d m} (h : Saturated A) {X : Mat d}
    (hx : X.IsHermitian) (ht : X.trace = 0) (hk : linearMeasurement A X = 0)
    (hn : X ≠ 0) : ∃ a : ℝ, 0 < a ∧ X * X = a • (1 : Mat d) := by
  have hz : ∑ i, hx.eigenvalues i = 0 := hx.trace_eq_sum_eigenvalues.symm.trans ht
  obtain ⟨i,j,he⟩ := extrema hz (mt hx.eigenvalues_eq_zero_iff.mp hn)
  have h1 := kernel_constraint hx hk h.contraction h.stable he (d / 2)
  have hd : (0 : ℝ) < d := by exact_mod_cast Nat.zero_lt_of_lt i.isLt
  have h2 : ((d : ℝ)/2)^2*(1 - 2 / (d : ℝ)) + 2*(d/2) - (d/2)^2 = (d : ℝ)/2 := by
    field_simp
    ring
  rw [h2] at h1
  have hr := he.rigid hz h1
  let a := hx.eigenvalues i ^ 2
  let D : Mat d := diagonal hx.eigenvalues
  have hD : D * D = a • (1 : Mat d) := by
    unfold D
    rw [diagonal_mul_diagonal]
    ext k l
    by_cases h : k = l
    · subst l
      simp only [diagonal_apply_eq,← sq,hr k,Matrix.smul_apply,Matrix.one_apply_eq,
        smul_eq_mul,mul_one,a]
    · simp [diagonal_apply_ne _ h,Matrix.one_apply_ne h]
  refine ⟨a,sq_pos_of_pos he.pos,?_⟩
  conv_lhs => rw [spectral X hx,rotate,← map_mul,hD,map_smul,map_one]

end FR11.RealStability
