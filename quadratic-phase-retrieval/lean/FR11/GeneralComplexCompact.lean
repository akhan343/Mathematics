module

public import FR11.GeneralTradeoff
public import FR11.GeneralInertia
public import Mathlib.Analysis.Matrix.Normed

/-!
# Positivity of the lifted gain for all complex retrieving families

Closedness uses the exact inertia condition. This allows projection of
the normalized difference cone to a compact set without treating
positive rank-two matrices as differences.
-/

@[expose] public section
noncomputable section

open Matrix Complex
open scoped Matrix.Norms.Elementwise RealInnerProductSpace
namespace FR11.Stability

open Pauli
variable {d m : ℕ} {A : Family ℂ d m}

theorem closed_cone : IsClosed (differenceCone ℂ d) := by
  have he : differenceCone ℂ d = {X : Mat d | Xᴴ = X} ∩
      (Median.inertiaSet d 1 ∩ ((fun X => -X) ⁻¹' Median.inertiaSet d 1)) := by
    ext X
    constructor
    · intro h
      have hx := differenceCone_hermitian h
      have hh := (differenceCone_iff_inertia hx).mp h
      exact ⟨hx.eq,(Median.inertia_pos hx).mpr hh.1,(Median.inertia_neg hx).mpr
        (by simpa only [Median.count,Pi.neg_apply,neg_pos] using hh.2)⟩
    · rintro ⟨h,h1,h2⟩
      have hx : X.IsHermitian := h
      refine (differenceCone_iff_inertia hx).mpr ⟨(Median.inertia_pos hx).mp h1,?_⟩
      simpa only [Median.count,Pi.neg_apply,neg_pos] using (Median.inertia_neg hx).mp h2
  rw [he]
  exact (isClosed_eq continuous_id.matrix_conjTranspose continuous_id).inter
    ((Median.inertia_closed _ _).inter ((Median.inertia_closed _ _).preimage continuous_neg))

theorem decode_continuous : Continuous (decode (d := d)) := by
  have h : Continuous (fun x : Coordinates d => Matrix.of fun i j => x (i,j)) :=
    continuous_matrix fun i j => PiLp.continuous_apply 2 _ _
  exact (continuous_const (y := (1/2:ℝ))).smul ((hermitize d).continuous_of_finiteDimensional.comp h)

def unitCone (d : ℕ) := {H : Mat d | H ∈ differenceCone ℂ d ∧ frob H = 1}

theorem unitCone_compact : IsCompact (unitCone d) := by
  have h : unitCone d = decode '' (Metric.sphere (0 : Coordinates d) 1 ∩
      decode ⁻¹' differenceCone ℂ d) := by
    ext H
    constructor
    · rintro ⟨hc,hf⟩
      have hh := differenceCone_hermitian hc
      refine ⟨encode H,⟨?_,?_⟩,decode_encode hh⟩
      · rw [Metric.mem_sphere,dist_zero_right]
        nlinarith [normSq_encode hh,norm_nonneg (encode H)]
      · change decode (encode H) ∈ differenceCone ℂ d
        rwa [decode_encode hh]
    · rintro ⟨x,⟨hx,hc⟩,rfl⟩
      rw [Metric.mem_sphere,dist_zero_right] at hx
      refine ⟨hc,?_⟩
      rw [← normSq_encode (decode_hermitian _),encode_decode,hx,one_pow]
  rw [h]
  exact ((isCompact_sphere _ _).inter_right
    (closed_cone.preimage decode_continuous)).image decode_continuous

theorem cone_smul {H : Mat d} (h : H ∈ differenceCone ℂ d) {t : ℝ} (ht : 0 ≤ t) :
    t • H ∈ differenceCone ℂ d := by
  obtain ⟨x,y,rfl⟩ := h
  have he (x : Fin d → ℂ) : lift (Real.sqrt t • x) = t • lift x := by
    ext i j
    simp only [lift_apply,Pi.smul_apply,Matrix.smul_apply,Complex.real_smul,
      star_mul,Complex.star_def,conj_ofReal]
    rw [show ((t:ℝ):ℂ) = (Real.sqrt t : ℂ)*Real.sqrt t by
      rw [← ofReal_mul,Real.mul_self_sqrt ht]]
    ring
  exact ⟨Real.sqrt t • x,Real.sqrt t • y,by rw [he x,he y,smul_sub]⟩

theorem frob_smul (t : ℝ) (H : Mat d) : frob (t • H) = t^2 * frob H := by
  simp only [frob,Matrix.smul_apply,Complex.real_smul,normSq_mul,normSq_ofReal,
    sq,← Finset.mul_sum]

theorem energy_smul (t : ℝ) (H : Mat d) :
    energy A (t • H) = t^2 * energy A H := by
  simp only [energy,Matrix.mul_smul,trace_smul,Complex.real_smul,normSq_mul,normSq_ofReal,
    sq,← Finset.mul_sum]

theorem frob_pos {H : Mat d} (hn : H ≠ 0) : 0 < frob H := lt_of_le_of_ne
  (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => normSq_nonneg _)
  (Ne.symm (mt frob_eq_zero.mp hn))

theorem normalize_cone {H : Mat d} (h : H ∈ differenceCone ℂ d) (hn : H ≠ 0) :
    (Real.sqrt (frob H))⁻¹ • H ∈ unitCone d := by
  have hp := frob_pos hn
  refine ⟨cone_smul h (by positivity),?_⟩
  rw [frob_smul,inv_pow,Real.sq_sqrt hp.le,inv_mul_cancel₀ hp.ne']

theorem unitCone_nonempty (hd : 0 < d) : (unitCone d).Nonempty := by
  let H := lift (fun _ : Fin d => (1:ℂ)) - lift (fun _ => 0)
  have he : H ∈ differenceCone ℂ d := ⟨_,_,rfl⟩
  have hn : H ≠ 0 := by
    intro hz
    have hh := congrArg (fun X => X ⟨0,hd⟩ ⟨0,hd⟩) hz
    simp [H] at hh
  exact ⟨_,normalize_cone he hn⟩

theorem minimum_exists (hd : 0 < d) (A : Family ℂ d m) :
    ∃ X ∈ unitCone d, Stable A (energy A X) := by
  have hc : Continuous (energy A) := by
    apply continuous_finsetSum
    intro j _
    exact continuous_normSq.comp (continuous_const.matrix_mul continuous_id).matrix_trace
  obtain ⟨X,hx,he⟩ := unitCone_compact.exists_isMinOn (unitCone_nonempty hd) hc.continuousOn
  refine ⟨X,hx,fun H hH => ?_⟩
  by_cases hn : H = 0
  · simp [hn,frob,energy]
  have hh := he (normalize_cone hH hn)
  have hp := frob_pos hn
  change energy A X ≤ energy A ((Real.sqrt (frob H))⁻¹ • H) at hh
  rw [energy_smul,inv_pow,Real.sq_sqrt hp.le,inv_mul_eq_div] at hh
  exact (le_div_iff₀ hp).mp hh

theorem stable_iff_retrieves (hd : 0 < d) :
    (∃ c, 0 < c ∧ Stable A c) ↔ Retrieves A := by
  constructor
  · rintro ⟨_,hc,hs⟩
    exact hs.retrieves hc
  intro hr
  obtain ⟨H,⟨hh,h1⟩,hs⟩ := minimum_exists hd A
  refine ⟨_,?_,hs⟩
  refine lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => normSq_nonneg _) ?_
  intro he
  have hk : linearMeasurement A H = 0 := by
    funext i
    exact normSq_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg
      (f := fun j => normSq (trace (A j * H))) (s := Finset.univ)
      (fun _ _ => normSq_nonneg _)).mp he.symm i (Finset.mem_univ _))
  have hn : H ∈ (LinearMap.ker (linearMeasurement A) : Set _) ∩ differenceCone ℂ d :=
    ⟨LinearMap.mem_ker.mpr hk,hh⟩
  rw [retrieves_iff_kernel.mp hr,Set.mem_singleton_iff] at hn
  linarith [frob_eq_zero.mpr hn]

end FR11.Stability
