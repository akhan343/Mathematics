module
public import RA18.Refinement
@[expose] public section
/-! Sharp inverse constants for complementary real dimensions.
A threshold is admissible precisely when it bounds every isometry.
The set of admissible squared thresholds is closed and nonempty. -/
open Matrix Finset
noncomputable section
namespace RA18

/-- A common bound on the squared inverse norm of some basis in each isometry. -/
def GuaranteedInverseSq (r n : ℕ) (b : ℝ) : Prop :=
  ∀ U : Frame (Fin n) r, ortho U →
    ∃ e : Fin r ↪ Fin n, (rows U e).det ≠ 0 ∧
      ∀ y, ((rows U e)⁻¹ *ᵥ y) ⬝ᵥ ((rows U e)⁻¹ *ᵥ y) ≤ b * (y ⬝ᵥ y)

/-- The optimal uniform inverse spectral norm, with rank first as in t(r,n). -/
def t (r n : ℕ) : ℝ := Real.sqrt (sInf {b | GuaranteedInverseSq r n b})

variable {r n k : ℕ} {b : ℝ}

lemma pull_energy (h : GuaranteedInverseSq r n b)
    (A : Frame (Fin n) r) (hf : full A) :
    ∃ e : Fin r ↪ Fin n, ∀ x, (A *ᵥ x) ⬝ᵥ (A *ᵥ x) ≤
      b * ((rows A e *ᵥ x) ⬝ᵥ (rows A e *ᵥ x)) := by
  obtain ⟨e,hd,he⟩ := h _ (normalized hf)
  refine ⟨e,fun x => ?_⟩
  let z := root A *ᵥ x
  have hz : normalizeFrame A *ᵥ z = A *ᵥ x := by
    unfold normalizeFrame z
    rw [mulVec_mulVec,Matrix.mul_assoc,nonsing_inv_mul _ (root_unit hf),Matrix.mul_one]
  have hz' : rows (normalizeFrame A) e *ᵥ z = rows A e *ᵥ x :=
    funext fun i => congrFun hz (e i)
  specialize he (rows (normalizeFrame A) e *ᵥ z)
  rw [mulVec_mulVec,nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hd),one_mulVec,
      ← norm_eq (normalized hf) z,hz,hz'] at he
  exact he

/-- Repeat coordinate rows so that a constant signal has total energy n
and selected energy r for every choice of r rows. -/
private lemma bound_gt_one (hr : 0 < r) (hn : r < n)
    (h : GuaranteedInverseSq r n b) : 1 < b := by
  let f (i : Fin n) : Fin r := if hi : i.val < r then ⟨i.val, hi⟩ else ⟨0,hr⟩
  let A : Frame (Fin n) r := Matrix.of fun i => Pi.single (f i) (1:ℝ)
  have ev (x : Fin r → ℝ) (i : Fin n) : (A *ᵥ x) i = x (f i) :=
    single_one_dotProduct _ _
  have hf : full A := by
    intro x y he
    funext j
    have hj := congrFun he (Fin.castLE hn.le j)
    rw [ev,ev] at hj
    simpa [f,j.isLt] using hj
  obtain ⟨e,he⟩ := pull_energy h A hf
  let x := fun _ : Fin r => (1:ℝ)
  specialize he x
  rw [show A *ᵥ x = fun _ => (1:ℝ) from funext (ev x),
      show rows A e *ᵥ x = x from funext (fun i => ev x (e i))] at he
  norm_num [x,dotProduct] at he
  have hr' : (r:ℝ) < n := by exact_mod_cast hn
  by_contra! hle
  exact hr'.not_ge (he.trans (mul_le_of_le_one_left (by positivity) hle))

private lemma swap_bound (hr : 0 < r) (hk : 0 < k) (hn : n = r+k)
    (h : GuaranteedInverseSq k n b) : GuaranteedInverseSq r n b := by
  have h1 := bound_gt_one hk (by omega) h
  have hp : 0 < b := by linarith
  let w := fun _ : Fin n => b⁻¹
  have hw (i) : 0 < w i := inv_pos.mpr hp
  have hl (i) : w i < 1 := inv_lt_one_of_one_lt₀ h1
  intro U ho
  have hcard : Fintype.card (Fin n) = r+k := by simpa using hn
  obtain ⟨N,hN,hU⟩ := kernel_frame U hcard.ge
  obtain ⟨e,he⟩ := pull_energy h _ (full_rescale N hN w hw hl)
  have hwN : Weighted (rescale N w) w := by
    refine ⟨univ.map e,by simp,fun x => ?_⟩
    unfold w
    rw [← Finset.mul_sum,sum_map,inv_mul_le_iff₀ hp]
    specialize he x
    simp only [dotProduct,← sq] at he
    exact he
  obtain ⟨S,hS,hx⟩ := complement_at U N hcard hN hU w hw hl hwN
  have hcap : Captures (signals U) r b⁻¹ :=
    ⟨S,hS,fun x => by rw [mul_sum]; exact hx x⟩
  obtain ⟨e,hf⟩ := matrix_capture ho (by omega) hcap
  have floor (x) : x ⬝ᵥ x ≤ b * ((rows U e *ᵥ x) ⬝ᵥ (rows U e *ᵥ x)) :=
    (inv_mul_le_iff₀ hp).mp (hf x)
  have hd : (rows U e).det ≠ 0 := by
    intro hz
    obtain ⟨x,hx,hz⟩ := exists_mulVec_eq_zero_iff.mpr hz
    specialize floor x
    rw [hz,zero_dotProduct,mul_zero] at floor
    exact (self_pos hx).not_ge floor
  refine ⟨e,hd,fun y => ?_⟩
  simpa only [mulVec_mulVec,mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hd),one_mulVec]
    using floor ((rows U e)⁻¹ *ᵥ y)

theorem inverse_complement_iff (hr : 0 < r) (hn : r < n) (b : ℝ) :
    GuaranteedInverseSq r n b ↔ GuaranteedInverseSq (n-r) n b :=
  ⟨swap_bound (by omega) hr (by omega),swap_bound hr (by omega) (by omega)⟩

theorem t_complement (hr : 0 < r) (hn : r < n) : t r n = t (n-r) n := by
  have he : {b | GuaranteedInverseSq r n b} = {b | GuaranteedInverseSq (n-r) n b} :=
    Set.ext fun b => inverse_complement_iff hr hn b
  rw [t,t,he]

private lemma bounds_nonempty (hn : r < n) : {b | GuaranteedInverseSq r n b}.Nonempty := by
  by_cases hk : 3 ≤ min r (n-r)
  · exact ⟨_,all_ranks hn.le hk⟩
  refine ⟨n,fun U ho => ?_⟩
  obtain ⟨e,he⟩ := rank_or_corank_two hn (by omega) U ho
  exact ⟨e,floor_iff_inverse.mp he⟩

private lemma bounds_closed (r n : ℕ) : IsClosed {b | GuaranteedInverseSq r n b} := by
  classical
  simp only [GuaranteedInverseSq,Set.ofPred_forall,Set.ofPred_exists,Set.ofPred_and]
  refine isClosed_iInter fun U => isClosed_iInter fun _ =>
    isClosed_iUnion_of_finite fun e => IsClosed.inter ?_ ?_
  · by_cases h : (rows U e).det = 0 <;> simp [h]
  exact isClosed_iInter fun y => isClosed_le continuous_const (continuous_id.mul continuous_const)

/-- The infimum in the definition of t is attained. -/
theorem t_sq_le_iff (hr : 0 < r) (hn : r < n) (b : ℝ) :
    (t r n)^2 ≤ b ↔ GuaranteedInverseSq r n b := by
  let M := {c | GuaranteedInverseSq r n c}
  have hb : ∀ c ∈ M, 0 ≤ c := fun _ hc => zero_le_one.trans (bound_gt_one hr hn hc).le
  have hl : BddBelow M := ⟨0,fun {_} hc => hb _ hc⟩
  have hm : sInf M ∈ M := (bounds_closed r n).csInf_mem (bounds_nonempty hn) hl
  change (Real.sqrt (sInf M))^2 ≤ b ↔ _
  rw [Real.sq_sqrt (hb _ hm)]
  refine ⟨fun h U ho => ?_,fun h => csInf_le hl h⟩
  obtain ⟨e,hd,he⟩ := (show GuaranteedInverseSq r n (sInf M) from hm) U ho
  exact ⟨e,hd,fun y => (he y).trans (mul_le_mul_of_nonneg_right h (self_nn y))⟩

/-- At the conjectured threshold this is exactly the project's GTZ predicate. -/
theorem t_sq_le_n_iff (hr : 0 < r) (hn : r < n) :
    (t r n)^2 ≤ (n:ℝ) ↔ statement n r := by
  rw [t_sq_le_iff hr hn]
  constructor
  · intro h U ho
    obtain ⟨e,he⟩ := h U ho
    exact ⟨e,floor_iff_inverse.mpr he⟩
  intro h U ho
  obtain ⟨e,he⟩ := h U ho
  exact ⟨e,floor_iff_inverse.mp he⟩

theorem t_rank_three (hn : 3 < n) :
    t 3 n = t (n-3) n ∧ t 3 n ≤ Real.sqrt (8 * (n:ℝ) / 7) := by
  refine ⟨t_complement (by decide) hn,?_⟩
  have h := (t_sq_le_iff (by decide) hn ((8:ℝ)/7*n)).mpr
    (rank_three_seven_eighths hn.le (Or.inl rfl))
  rw [show (8:ℝ)/7*n = 8*n/7 by ring] at h
  exact Real.le_sqrt_of_sq_le h

theorem t_all_ranks (hk : 3 ≤ min r (n-r)) :
    let k := min r (n-r)
    (t r n)^2 ≤ (8:ℝ)/21 * k * ((n:ℝ)-k+3) := by
  have hn : r < n := by omega
  have h := (t_sq_le_iff (by omega) hn _).mpr (all_ranks hn.le hk)
  simpa only [Nat.cast_add,Nat.cast_ofNat,Nat.cast_sub (by omega : min r (n-r) ≤ n)] using h

theorem t_refined (hk : 4 ≤ min r (n-r)) :
    let k := min r (n-r)
    (t r n)^2 ≤ (4:ℝ)/11 * k * ((n:ℝ)-k+3) := by
  have hn : r < n := by omega
  have h := (t_sq_le_iff (by omega) hn _).mpr (refined_inverse hn.le hk)
  simpa only [Nat.cast_add,Nat.cast_ofNat,Nat.cast_sub (by omega : min r (n-r) ≤ n)] using h

#print axioms inverse_complement_iff
#print axioms t_complement
#print axioms t_sq_le_iff
#print axioms t_sq_le_n_iff
#print axioms t_rank_three
#print axioms t_all_ranks
#print axioms t_refined
end RA18
