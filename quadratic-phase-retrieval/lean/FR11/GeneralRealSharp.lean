module

public import FR11.GeneralRealSystems

/-!
# Exact threshold for real symmetric measurements at squared gain 1 - 2/d

The normalization is the ambient operator norm between the real Hilbert
spaces of symmetric matrices and measurement vectors.
-/

@[expose] public section
noncomputable section

open Matrix

namespace FR11.RealStability

variable {d m n : ℕ}

theorem energy_nonneg (A : Family ℝ d m) (H : Mat d) : 0 ≤ energy A H :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem Ortho.contractive {A : Family ℝ d n} (h : Ortho A) : Contractive A := by
  obtain ⟨B,_,he⟩ := h.complement
  intro H hh
  linarith [he H hh, energy_nonneg B H]

theorem embed_cone {H : Mat d} (he : H ∈ differenceCone ℝ d) :
    embed d H ∈ differenceCone ℂ d := by
  obtain ⟨x,y,rfl⟩ := he
  refine ⟨Complex.ofReal ∘ x,Complex.ofReal ∘ y,?_⟩
  ext
  simp [embed]

theorem embed_frob {H : Mat d} (hh : H.IsHermitian) :
    Stability.frob (embed d H) = frob H := by
  rw [Stability.frob_trace (embed_hermitian hh),← map_mul,embed_trace,Complex.ofReal_re]
  rfl

namespace Spin

variable {G : Family ℝ d n}

theorem bound (h : Spin G) {H : Mat d} (he : H ∈ differenceCone ℝ d) :
    (trace H)^2 + ∑ i, trace (G i * H)^2 ≤ 2 * frob H := by
  have hs := h.complexify.bound (embed_cone he)
  rw [embed_trace,Complex.ofReal_re,embed_frob (differenceCone_hermitian he)] at hs
  simpa only [Stability.Spin.coefficients,Function.comp_apply,← map_mul,
    embed_trace,Complex.ofReal_re] using hs

def withIdentity (G : Family ℝ d n) : Family ℝ d (n+1) :=
  Fin.cons (α := fun _ => Mat d) 1 G

theorem withIdentity_hermitian (h : Spin G) (i : Fin (n+1)) :
    (withIdentity G i).IsHermitian := by
  cases i using Fin.cases with
  | zero => exact isHermitian_one
  | succ i => exact h.herm i

theorem withIdentity_gram (h : Spin G) (i j : Fin (n+1)) :
    trace (withIdentity G i * withIdentity G j) = if i = j then (d : ℝ) else 0 := by
  cases i using Fin.cases with
  | zero =>
    cases j using Fin.cases with
    | zero => simp [withIdentity]
    | succ j => simp [withIdentity,h.traceless, Ne.symm (Fin.succ_ne_zero j)]
  | succ i =>
    cases j using Fin.cases with
    | zero => simp [withIdentity,h.traceless]
    | succ j =>
      by_cases hi : i = j
      · subst j
        simp [withIdentity,h.squares]
      simp only [withIdentity,Fin.cons_succ,Fin.succ_inj,ite_eq_right hi]
      have he : trace (G i * G j) = -trace (G i * G j) := by
        calc
          _ = -trace (G j * G i) := by rw [h.anti i j hi, trace_neg]
          _ = _ := by rw [trace_mul_comm (G j)]
      linear_combination he/2

def rows (G : Family ℝ d n) : Family ℝ d (n+1) :=
  fun i => (Real.sqrt d)⁻¹ • withIdentity G i

theorem rows_hermitian (h : Spin G) (i : Fin (n+1)) :
    (rows G i).IsHermitian := (h.withIdentity_hermitian _).smul (IsSelfAdjoint.all _)

theorem rows_ortho (h : Spin G) (hd : 0 < d) : Ortho (rows G) := by
  refine ⟨h.rows_hermitian, fun i j => ?_⟩
  rw [rows, rows, Matrix.smul_mul, Matrix.mul_smul, trace_smul, trace_smul,
    h.withIdentity_gram, smul_smul, ← mul_inv, Real.mul_self_sqrt (by positivity)]
  split
  · rw [smul_eq_mul,inv_mul_cancel₀ (by positivity)]
  · rw [smul_zero]

theorem rows_energy (H : Mat d) :
    energy (rows G) H =
      ((trace H) ^ 2 + ∑ i, trace (G i * H) ^ 2) / d := by
  have he (i : Fin (n+1)) :
      trace (rows G i * H) ^ 2 = (trace (withIdentity G i * H)) ^ 2 / d := by
    rw [rows,Matrix.smul_mul,trace_smul,smul_eq_mul,mul_pow,inv_pow,
      Real.sq_sqrt (by positivity),div_eq_inv_mul]
  simp only [energy,he,← Finset.sum_div,Fin.sum_univ_succ,withIdentity,
    Fin.cons_zero,one_mul,Fin.cons_succ]

theorem complement_saturated (h : Spin G) (hd : 0 < d) :
    ∃ A : Family ℝ d (ambient d-(n+1)), Ortho A ∧ Saturated A := by
  obtain ⟨A,ha,he⟩ := (h.rows_ortho hd).complement
  refine ⟨A,ha,ha.herm,ha.contractive,fun H hH => ?_⟩
  have hh : H.IsHermitian := by
    obtain ⟨x,y,rfl⟩ := hH
    exact (lift_hermitian x).sub (lift_hermitian y)
  have hn := he H hh
  have hb := div_le_div_of_nonneg_right (h.bound hH) (Nat.cast_nonneg (α := ℝ) d)
  rw [rows_energy H] at hn
  rw [sub_mul, one_mul, div_mul_eq_mul_div]
  linarith

end Spin

theorem Stable.retrieves {A : Family ℝ d m} {c : ℝ} (h : Stable A c) (hc : 0 < c) :
    Retrieves A := by
  intro x y he
  have hz : linearMeasurement A (lift x - lift y) = 0 := by
    rw [map_sub,linearMeasurement_lift,linearMeasurement_lift,he,sub_self]
  have hh : energy A (lift x - lift y) = 0 := by
    change (∑ i, linearMeasurement A (lift x - lift y) i ^ 2) = 0
    simp [hz]
  have hn := h (lift x - lift y) ⟨x,y,rfl⟩
  rw [hh] at hn
  apply lift_eq_iff_phase.mp
  apply sub_eq_zero.mp
  by_contra he'
  exact hn.not_gt (mul_pos hc (frob_pos ((lift_hermitian x).sub (lift_hermitian y)) he'))

theorem Saturated.retrieves {A : Family ℝ d m} (h : Saturated A) (hd : 2 < d) :
    Retrieves A := by
  apply h.stable.retrieves
  have hp : (2 : ℝ) < d := by exact_mod_cast hd
  exact sub_pos.mpr ((div_lt_one (by linarith)).mpr hp)

theorem Saturated.pad {A : Family ℝ d m} (h : Saturated A) (hn : m ≤ n) :
    ∃ B : Family ℝ d n, Saturated B := by
  induction hn with
  | refl => exact ⟨A,h⟩
  | @step k _ ih =>
    obtain ⟨B,hb⟩ := ih
    let C : Family ℝ d (k+1) := Fin.cons (α := fun _ => Mat d) 0 B
    have he (H : Mat d) : energy C H = energy B H := by
      simp [energy,C,Fin.sum_univ_succ]
    refine ⟨C,?_,fun H hH => (he H).le.trans (hb.contraction H hH),
      fun H hH => (hb.stable H hH).trans (he H).ge⟩
    intro j
    cases j using Fin.cases with
    | zero => exact isHermitian_zero
    | succ j => exact hb.herm j

/-- The sharp budget is attained by orthonormal rows. -/
theorem saturated_ortho (hd : 0 < d) :
    ∃ A : Family ℝ d (stableCount d), Ortho A ∧ Saturated A := by
  obtain ⟨G,hg⟩ := Spin.exists_max hd
  exact hg.complement_saturated hd

/-- An exact threshold for the additional stability target. -/
theorem saturated_iff (hd : 0 < d) :
    (∃ A : Family ℝ d m, Saturated A) ↔ stableCount d ≤ m := by
  refine ⟨fun ⟨_,h⟩ => h.count hd, fun hm => ?_⟩
  obtain ⟨A,_,ha⟩ := saturated_ortho hd
  exact ha.pad hm

/-- Every measurement count at or above the threshold permits global
phase retrieval with the prescribed stability, for d ≥ 3. -/
theorem stable_retrieval_iff (hd : 2 < d) :
    (∃ A : Family ℝ d m, Saturated A ∧ Retrieves A) ↔ stableCount d ≤ m := by
  rw [← saturated_iff (by omega : 0 < d)]
  exact ⟨fun ⟨A,h,_⟩ => ⟨A,h⟩, fun ⟨A,h⟩ => ⟨A,h,h.retrieves hd⟩⟩

end FR11.RealStability
