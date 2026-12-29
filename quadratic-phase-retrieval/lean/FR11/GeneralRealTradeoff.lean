module

public import FR11.GeneralRealMedian

/-!
# An exact interval of the gain versus measurement-count tradeoff

For d ≥ 2 put q = 2 floor(d/2). In the final r(q)+1 real
codimensions, the optimum squared gain has just three levels.
-/

@[expose] public section
noncomputable section

open Matrix


namespace FR11.RealStability.Lifted



variable {d q m n : ℕ}

def Attainable (d m : ℕ) (c : ℝ) : Prop :=
  ∃ A : Family ℝ d m, (∀ i, (A i).IsHermitian) ∧ Contractive A ∧ Stable A c

theorem Attainable.mono {c : ℝ} (h : Attainable d m c) (hn : m ≤ n) :
    Attainable d n c := by
  induction hn with
  | refl => exact h
  | @step k _ ih =>
    obtain ⟨B,hh,hc,hs⟩ := ih
    let C : Family ℝ d (k+1) := Fin.cons (α := fun _ => Mat d) 0 B
    have he (H : Mat d) : energy C H = energy B H := by
      simp [energy,C,Fin.sum_univ_succ]
    refine ⟨C,?_,fun H hH => (he H).le.trans (hc H hH),
      fun H hH => (hs H hH).trans (he H).ge⟩
    intro j
    cases j using Fin.cases with
    | zero => exact isHermitian_zero
    | succ j => exact hh j

theorem attainable_full : Attainable d (ambient d) 1 := by
  have he : Ortho (Fin.elim0 : Family ℝ d 0) :=
    ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  obtain ⟨A,ho,h⟩ := he.complement
  refine ⟨A,ho.herm,ho.contractive,fun H hh => ?_⟩
  simpa [energy] using (h H (differenceCone_hermitian hh)).ge

theorem gain_bound_full {c : ℝ} (h : Attainable d m c) (hd : 0 < d) : c ≤ 1 := by
  obtain ⟨A,_,hc,hs⟩ := h
  let H := lift (fun _ : Fin d => (1 : ℝ)) - lift (fun _ => 0)
  have he : H ∈ differenceCone ℝ d := ⟨_,_,rfl⟩
  have hn : H ≠ 0 := by
    intro hz
    have hh := congrArg (fun X => X ⟨0,hd⟩ ⟨0,hd⟩) hz
    simp [H] at hh
  have hp := frob_pos (differenceCone_hermitian he) hn
  apply (mul_le_mul_iff_left₀ hp).mp
  rw [one_mul]
  exact (hs H he).trans (hc H (differenceCone_hermitian he))

theorem trace_sq_le {H : Mat d} (he : H ∈ differenceCone ℝ d) :
    (trace H)^2 ≤ frob H := by
  have ht := Stability.trace_sq_le (embed_cone he)
  rwa [embed_trace,Complex.ofReal_re,embed_frob (differenceCone_hermitian he)] at ht

theorem gain_bound_one {A : Family ℝ d m} (hm : m < ambient d)
    (hc : Contractive A) {c : ℝ} (hs : Stable A c) :
    c ≤ 1 - 1 / (d : ℝ) := by
  have hp : 0 < Module.finrank ℝ (Null A) := by
    have := nullity A
    omega
  have hd : 0 < d := Nat.pos_of_ne_zero (fun h => by simp [h,ambient] at hm)
  let _ := Module.finrank_pos_iff.mp hp
  obtain ⟨x,hx⟩ := exists_ne (0 : Null A)
  have hh : (realize A x).IsHermitian := decode_hermitian _
  exact gain_of_capture hh (Stability.single_capture _ hd) (realize_ne hx)
    (LinearMap.mem_ker.mp x.property) hc hs

theorem gain_bound_two {A : Family ℝ d m} (hm : m+1 < ambient d)
    (hc : Contractive A) {c : ℝ} (hs : Stable A c) :
    c ≤ 1 - 1 / ((d/2 : ℕ) : ℝ) := by
  obtain ⟨X,hx,hn,hk,hp,hq⟩ := balanced A hm
  have he := Stability.Median.balanced_capture (mt hx.eigenvalues_eq_zero_iff.mp hn) hp hq
  exact gain_of_capture hx he hn hk hc hs

theorem attainable_one (hd : 0 < d) : Attainable d (ambient d-1) (1 - 1/(d:ℝ)) := by
  let G : Family ℝ d 0 := Fin.elim0
  have hg : Spin G := ⟨⟨fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩,
    fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩
  have hr : Discard (Spin.rows G) (1/(d:ℝ)) := by
    intro H he
    rw [Spin.rows_energy,Fin.sum_univ_zero,add_zero,
      one_div, ← div_eq_inv_mul]
    exact div_le_div_of_nonneg_right (trace_sq_le he) (Nat.cast_nonneg _)
  obtain ⟨A,ho,hs⟩ := hr.complement (hg.rows_ortho hd)
  exact ⟨A,ho.herm,ho.contractive,hs⟩

theorem attainable_block (hq : 0 < q) (hqd : q ≤ d) :
    Attainable d (ambient d-(generatorCount q + 1)) (1 - 2/(q:ℝ)) := by
  obtain ⟨G,hg⟩ := Spin.exists_max hq
  have hr : Discard (Spin.rows G) (2/(q:ℝ)) := by
    intro H he
    rw [Spin.rows_energy,div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (hg.bound he) (Nat.cast_nonneg _)
  obtain ⟨A,ho,hs⟩ := (hr.expand hqd (by positivity)).complement ((hg.rows_ortho hq).expand hqd)
  exact ⟨A,ho.herm,ho.contractive,hs⟩

/-- The proved interval starts with this many measurements. -/
def start (d : ℕ) := ambient d - (generatorCount (2*(d/2)) + 1)

/-- The best squared lower gain on the proved interval. -/
def profile (d m : ℕ) : ℝ :=
  if ambient d ≤ m then 1 else if m+1 = ambient d then 1 - 1/(d : ℝ)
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
  rw [Nat.cast_mul,Nat.cast_ofNat,
    div_mul_eq_div_div, div_self (two_ne_zero (α := ℝ))] at he
  exact he.mono hm

theorem profile_upper (hd : 0 < d) {c : ℝ} (h : Attainable d m c) : c ≤ profile d m := by
  unfold profile
  split
  · exact gain_bound_full h hd
  obtain ⟨A,_,hc,hs⟩ := h
  split
  · exact gain_bound_one (by omega) hc hs
  · exact gain_bound_two (by omega) hc hs

/-- The exact optimum under ambient contraction for all counts from
`start d` upward. This is a maximum attained by a block construction
followed by orthonormal extension and possible zero-padding. -/
theorem profile_optimal (hd : 2 ≤ d) (hm : start d ≤ m) :
    IsGreatest {c | Attainable d m c} (profile d m) :=
  ⟨attainable_profile hd hm, fun _ h => profile_upper (by omega) h⟩

end FR11.RealStability.Lifted
