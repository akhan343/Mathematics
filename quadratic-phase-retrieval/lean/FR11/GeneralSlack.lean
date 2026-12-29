module

public import FR11.GeneralAverage

/-!
# A quantitative deficit in the bilinear margin bound

Diagonalize a nonzero traceless kernel element. The excesses in the
diagonal tests are nonnegative, and the weighted sum of those excesses
is fixed by the kernel equation. This gives an explicit improvement
over the unweighted average whenever there is room in the kernel.
-/

@[expose] public section
noncomputable section

open Matrix
namespace FR11.RealStability

variable {d m : ℕ} {A : Family ℝ d m}

theorem bilinear_change_basis (U : unitaryGroup (Fin d) ℝ)
    {g : ℝ} (hs : BilinearGain A g) :
    BilinearGain (fun j => star (U : Mat d) * A j * (U : Mat d)) g := by
  have hu : (U : Mat d)ᵀ * (U : Mat d) = 1 := by
    simpa only [star_eq_conjTranspose,conjTranspose_eq_transpose_of_trivial]
      using Unitary.coe_star_mul_self U
  have he (v w : Fin d → ℝ) : ((U : Mat d) *ᵥ v) ⬝ᵥ w = v ⬝ᵥ ((U : Mat d)ᵀ *ᵥ w) := by
    rw [dotProduct_mulVec v,vecMul_transpose]
  have hm (v : Fin d → ℝ) : ((U : Mat d) *ᵥ v) ⬝ᵥ ((U : Mat d) *ᵥ v) = v ⬝ᵥ v := by
    rw [he,mulVec_mulVec,hu,one_mulVec]
  intro v w
  have hh := hs ((U : Mat d) *ᵥ v) ((U : Mat d) *ᵥ w)
  simp only [hm,he,mulVec_mulVec,star_eq_conjTranspose,
    conjTranspose_eq_transpose_of_trivial,Matrix.mul_assoc] at hh ⊢
  exact hh

set_option maxHeartbeats 800000 in
theorem ker_diagonalize {g : ℝ} (hg : Attainable d m g) (hm : m+1 < ambient d) :
    ∃ (B : Family ℝ d m) (f : Fin d → ℝ), (∀ j, (B j).IsHermitian) ∧
      (∀ j, frob (B j) ≤ 1) ∧ BilinearGain B g ∧
      (∑ i, f i) = 0 ∧ 0 < ∑ i, f i^2 ∧ ∀ j, (∑ i, f i * B j i i) = 0 := by
  obtain ⟨A,ha,hc,hs⟩ := hg
  have hp : 0 < Module.finrank ℝ (Traceless A) := by
    have := augmented_nullity A
    omega
  let _ := Module.finrank_pos_iff.mp hp
  obtain ⟨x,hn⟩ := exists_ne (0 : Traceless A)
  have hx : (represent A x).IsHermitian := decode_hermitian _
  have hk : linearMeasurement A (represent A x) = 0 :=
    congrArg Prod.snd (LinearMap.mem_ker.mp x.property)
  let f := hx.eigenvalues
  let U := hx.eigenvectorUnitary
  let B : Family ℝ d m := fun j => star (U : Mat d) * A j * (U : Mat d)
  have he : (U : Mat d) * star (U : Mat d) = 1 := Unitary.coe_mul_star_self U
  refine ⟨B,f,fun j => isHermitian_conjTranspose_mul_mul (U : Mat d) (ha j),?_,
    bilinear_change_basis U hs,hx.trace_eq_sum_eigenvalues.symm.trans (traceless x),?_,?_⟩
  · intro j
    have h : frob (B j) = frob (A j) := by
      simp only [frob,B,Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (U : Mat d),he,one_mul,trace_mul_comm,
        Matrix.mul_assoc,Matrix.mul_assoc,he,mul_one]
    rw [h]
    exact row_bound ha hc j
  · have hb := frob_pos hx (represent_ne hn)
    rw [frob,spectral _ hx,rotate_trace] at hb
    simpa only [sq] using hb
  · intro j
    have hb : trace (A j * represent A x) = 0 := congrFun hk j
    rw [spectral _ hx,rotate,Unitary.conjStarAlgAut_apply,trace_mul_cycle',
      ← Matrix.mul_assoc,← Matrix.mul_assoc] at hb
    simpa only [trace,diag_apply,Matrix.mul_diagonal,mul_comm,f,B,U] using hb

theorem pair_bound {f : Fin d → ℝ} (ht : ∑ i, f i = 0) {i j : Fin d} (hne : i ≠ j) :
    2*d*(f i*f j) ≤ ((d:ℝ)-2)*(∑ i, f i^2) := by
  let w : Fin d → ℝ := fun k => (if i=k then (d:ℝ) else 0) +
    (if j=k then (d:ℝ) else 0) - 2
  have h1 : (∑ k, f k * w k) = d*(f i+f j) := by
    simp [w,mul_sub,mul_add,mul_ite,Finset.sum_sub_distrib,
      Finset.sum_add_distrib,← Finset.sum_mul,ht]
    ring
  have h2 : (∑ k, w k^2) = 2*d*((d:ℝ)-2) := by
    have hl (k : Fin d) : w k^2 = 4 + (if i=k then (d:ℝ)^2-4*d else 0) +
        (if j=k then (d:ℝ)^2-4*d else 0) := by
      unfold w
      by_cases h : i = k
      · subst k
        simp [Ne.symm hne]
        ring
      by_cases h' : j = k <;> simp [h,h'] <;> ring
    simp [hl,Finset.sum_add_distrib]
    ring
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ f w
  rw [h1,h2] at h
  have hd : 0 < (d:ℝ) := by exact_mod_cast Nat.zero_lt_of_lt i.isLt
  apply (mul_le_mul_iff_right₀ (show (0:ℝ)<2*d by positivity)).mp
  linear_combination h + d^2*sq_nonneg (f i-f j)

end FR11.RealStability
