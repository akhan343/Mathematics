module

public import FR11.GeneralCompression

/-!
# An exact interval of the gain versus measurement-count tradeoff

For d ≥ 2 put q = 2 floor(d/2). In the final 2ν₂(q)+2 real
codimensions, the optimum squared gain has just three levels.
-/

@[expose] public section
noncomputable section

open Matrix Complex
open scoped ComplexConjugate

namespace FR11.Stability

open Pauli

variable {d q m n : ℕ}

def Attainable (d m : ℕ) (c : ℝ) : Prop :=
  ∃ A : Family ℂ d m, (∀ i, (A i).IsHermitian) ∧ Contractive A ∧ Stable A c

theorem Attainable.mono {c : ℝ} (h : Attainable d m c) (hn : m ≤ n) :
    Attainable d n c := by
  induction hn with
  | refl => exact h
  | @step k _ ih =>
    obtain ⟨B,hh,hc,hs⟩ := ih
    let C : Family ℂ d (k+1) := Fin.cons (α := fun _ => Mat d) 0 B
    have he (H : Mat d) : energy C H = energy B H := by
      simp [energy,C,Fin.sum_univ_succ]
    refine ⟨C,?_,fun H hH => (he H).le.trans (hc H hH),
      fun H hH => (hs H hH).trans (he H).ge⟩
    intro j
    cases j using Fin.cases with
    | zero => exact isHermitian_zero
    | succ j => exact hh j

theorem attainable_full : Attainable d (d*d) 1 := by
  have he : Ortho (Fin.elim0 : Family ℂ d 0) :=
    ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  obtain ⟨A,ho,h⟩ := he.complement
  refine ⟨A,ho.herm,ho.contractive,fun H hh => ?_⟩
  simpa [energy] using (h H (differenceCone_hermitian hh)).ge

theorem gain_bound_full {c : ℝ} (h : Attainable d m c) (hd : 0 < d) : c ≤ 1 := by
  obtain ⟨A,_,hc,hs⟩ := h
  let H := lift (fun _ : Fin d => (1 : ℂ)) - lift (fun _ => 0)
  have he : H ∈ differenceCone ℂ d := ⟨_,_,rfl⟩
  have hn : H ≠ 0 := by
    intro hz
    have hh := congrArg (fun X => X ⟨0,hd⟩ ⟨0,hd⟩) hz
    simp [H] at hh
  have hp : 0 < frob H := lt_of_le_of_ne
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => normSq_nonneg _)
    (Ne.symm (mt frob_eq_zero.mp hn))
  apply (mul_le_mul_iff_left₀ hp).mp
  rw [one_mul]
  exact (hs H he).trans (hc H (differenceCone_hermitian he))

theorem diagonal_inequality {H : Mat d} (he : H ∈ differenceCone ℂ d) (i j : Fin d) :
    (H i i).re * (H j j).re ≤ normSq (H i j) := by
  have hh := differenceCone_hermitian he
  obtain ⟨x,y,rfl⟩ := he
  have h := Pauli.minor x y i j i j
  dsimp only at h
  rw [star_entry hh i j, mul_conj, neg_mul, mul_conj] at h
  have hr := congrArg Complex.re h
  rw [sub_re, mul_re, im_diag hh, zero_mul, sub_zero, ofReal_re, neg_re, ofReal_re] at hr
  linarith [normSq_nonneg (x i * y j - x j * y i)]

theorem trace_sq_le {H : Mat d} (he : H ∈ differenceCone ℂ d) :
    (trace H).re^2 ≤ frob H := by
  simp only [trace,diag_apply,re_sum,sq,Finset.sum_mul,Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
    by rw [mul_comm]; exact diagonal_inequality he i j

theorem attainable_one (hd : 0 < d) : Attainable d (d*d-1) (1 - 1/(d:ℝ)) := by
  let G : Family ℂ d 0 := Fin.elim0
  have hg : Spin G := ⟨⟨fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩,
    fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩
  have hr : Discard (Spin.rows G) (1/(d:ℝ)) := by
    intro H he
    rw [hg.rows_energy (differenceCone_hermitian he),Fin.sum_univ_zero,add_zero,
      one_div, ← div_eq_inv_mul]
    exact div_le_div_of_nonneg_right (trace_sq_le he) (Nat.cast_nonneg _)
  obtain ⟨A,ho,hs⟩ := hr.complement (hg.rows_ortho hd)
  exact ⟨A,ho.herm,ho.contractive,hs⟩

theorem attainable_block (hq : 0 < q) (hqd : q ≤ d) :
    Attainable d (d*d-(Spin.size q + 1)) (1 - 2/(q:ℝ)) := by
  obtain ⟨G,hg⟩ := Spin.exists_max hq
  have hr : Discard (Spin.rows G) (2/(q:ℝ)) := by
    intro H he
    rw [hg.rows_energy (differenceCone_hermitian he),div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (hg.bound he) (Nat.cast_nonneg _)
  obtain ⟨A,ho,hs⟩ := (hr.expand hqd (by positivity)).complement ((hg.rows_ortho hq).expand hqd)
  exact ⟨A,ho.herm,ho.contractive,hs⟩

/-- The proved interval starts with this many measurements. -/
def start (d : ℕ) := d*d - (2 * (2*(d/2)).factorization 2 + 2)

/-- The best squared lower gain on the proved interval. -/
def profile (d m : ℕ) : ℝ :=
  if d*d ≤ m then 1 else if m+1 = d*d then 1 - 1/(d : ℝ)
  else 1 - 1/((d/2 : ℕ) : ℝ)

theorem attainable_profile (hd : 2 ≤ d) (hm : start d ≤ m) : Attainable d m (profile d m) := by
  unfold profile
  split
  · rename_i h
    exact attainable_full.mono h
  split
  · exact (attainable_one (by omega : 0 < d)).mono (by omega)
  have hq : 0 < 2 * (d/2) := by omega
  have he := attainable_block hq (by omega : 2 * (d/2) ≤ d)
  rw [Spin.size,ite_eq_left (dvd_mul_right _ _),Nat.cast_mul,Nat.cast_ofNat,
    div_mul_eq_div_div, div_self (two_ne_zero (α := ℝ))] at he
  exact he.mono hm

theorem profile_upper (hd : 0 < d) {c : ℝ} (h : Attainable d m c) : c ≤ profile d m := by
  unfold profile
  split
  · exact gain_bound_full h hd
  obtain ⟨A,ha,hc,hs⟩ := h
  split
  · exact gain_bound_one ha (by omega) hc hs
  · exact gain_bound_two ha (by omega) hc hs

/-- The exact optimum under ambient contraction for all counts from
`start d` upward. This is a maximum attained by a block construction
followed by orthonormal extension and possible zero-padding. -/
theorem profile_optimal (hd : 2 ≤ d) (hm : start d ≤ m) :
    IsGreatest {c | Attainable d m c} (profile d m) :=
  ⟨attainable_profile hd hm, fun _ h => profile_upper (by omega) h⟩

end FR11.Stability
