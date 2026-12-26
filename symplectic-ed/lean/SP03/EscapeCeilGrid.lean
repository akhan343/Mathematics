module
public import SP03.EscapeCeilCount

/-! A finite prefix separates solutions with given pole order and
ramification bound. Its exponents also detect every further ramification. -/
@[expose] public section
noncomputable section
namespace SP03.Series.EscapeCeil.Grid
open Matrix Gauge.Plane.Pole DiagPhase DiagPhase.FlowPole
open SP03.Series.Jet SP03.Series.Jet.FiniteCore
set_option maxHeartbeats 1200000
variable {s k L N : ℕ} {d : I → ℂ} {V : M} {X Z : HF} {q : ℚ}

def step (s : ℕ) := (s:ℚ)⁻¹
def pole (s k : ℕ) := -(k:ℚ) * step s
def point (s k i : ℕ) := exponent (step s) k i

theorem pos (h : 0 < s) : 0 < step s := inv_pos.mpr (by exact_mod_cast h)
theorem step_one (h : 0 < s) : (s:ℚ)*step s = 1 :=
  mul_inv_cancel₀ (by exact_mod_cast h.ne')
theorem pole_neg (h : 0 < s) (g : 0 < k) : pole s k < 0 :=
  mul_neg_of_neg_of_pos (by exact_mod_cast neg_neg_of_pos (show 0 < (k:ℚ) by exact_mod_cast g)) (pos h)

theorem phase_point (h : 0 < s) (k i : ℕ) : phase ((s:ℚ)*point s k i) = 1 := by
  apply (phase_one_iff _).mpr
  refine ⟨(i:ℤ)-k,?_⟩
  rw [point,exponent,mul_left_comm,step_one h,mul_one]
  push_cast
  rfl

def sample (s k L : ℕ) (X : HF) : Fin L → M := fun i => part (point s k i.val) X
def polynomial (s k : ℕ) (A : Fin L → M) : HF :=
  ∑ i : Fin L, mono (point s k i.val) (A i)

theorem at_point (h : 0 < s) (k : ℕ) (A : Fin L → M) (i : Fin L) :
    part (point s k i.val) (polynomial s k A) = A i := by
  rw [polynomial,part_sum,Finset.sum_eq_single i]
  · exact part_mono _
  · intro j _ n
    rw [mono_part,ite_eq_right]
    exact fun e => n (Fin.ext ((exponent_eq (pos h) k i.val j.val).mp e).symm)
  simp

theorem off_grid (s k : ℕ) (A : Fin L → M) (r : ℚ)
    (e : ¬∃ i : Fin L, r = point s k i.val) : part r (polynomial s k A) = 0 := by
  rw [polynomial,part_sum]
  apply Finset.sum_eq_zero
  intro i _
  rw [mono_part,ite_eq_right]
  exact fun h => e ⟨i,h⟩

theorem poly_low (h : 0 < s) (k : ℕ) (A : Fin L → M) :
    low (pole s k) (polynomial s k A) := by
  apply low_iff.mpr
  intro r u
  apply off_grid
  rintro ⟨i,rfl⟩
  have g : pole s k ≤ point s k i.val :=
    mul_le_mul_of_nonneg_right (by linarith [Nat.cast_nonneg (α:=ℚ) i.val]) (pos h).le
  exact (not_lt_of_ge g) u

theorem poly_fixed (h : 0 < s) (k : ℕ) (A : Fin L → M) :
    rot^[s] (polynomial s k A) = polynomial s k A := by
  apply part_ext
  intro r
  rw [iter]
  by_cases e : ∃ i : Fin L, r = point s k i.val
  · obtain ⟨i,rfl⟩ := e
    rw [phase_point h,one_smul]
  rw [off_grid _ _ _ _ e,smul_zero]

theorem head_sample (h : 0 < s) (x : low (pole s k) X) (y : lattice s X) (L : ℕ) :
    low (point s k L) (polynomial s k (sample s k L X) - X) := by
  apply low_iff.mpr
  intro r t
  rw [part_sub,sub_eq_zero]
  by_cases e : ∃ i : Fin L, r = point s k i.val
  · obtain ⟨i,rfl⟩ := e
    exact at_point h _ _ _
  rw [off_grid _ _ _ _ e]
  symm
  ext i j
  change (X i j).coeff r = 0
  by_contra n
  obtain ⟨z,b⟩ := y i j r n
  have r' : r = (z:ℚ)*step s := by
    rw [← b,mul_comm (s:ℚ),mul_assoc,step_one h,mul_one]
  have a : pole s k ≤ r := le_of_not_gt (fun v => n (x i j r v))
  rw [pole,r',mul_le_mul_iff_left₀ (pos h)] at a
  rw [point,exponent,r',mul_lt_mul_iff_left₀ (pos h)] at t
  have f : 0 ≤ z+(k:ℤ) := by
    exact_mod_cast (show (0:ℚ) ≤ (z:ℚ)+k by linarith)
  have g : z+(k:ℤ) < (L:ℤ) := by
    exact_mod_cast (show (z:ℚ)+k < (L:ℚ) by linarith)
  let l : Fin L := ⟨(z+k).toNat,by omega⟩
  have w : (l.val:ℚ)=(z:ℚ)+(k:ℚ) := by exact_mod_cast Int.toNat_of_nonneg f
  exact e ⟨l,by rw [point,exponent,w,add_sub_cancel_right,r']⟩

theorem cutoff (h : 0 < s) (m : s + 3*k ≤ 2*N) :
    (1-pole s k)/2 ≤ point s k N := by
  have u : (s:ℚ)+3*k ≤ 2*N := by exact_mod_cast m
  have v := mul_le_mul_of_nonneg_right u (pos h).le
  unfold pole point exponent
  linarith [step_one h]

theorem determines (a : AlgebraicIndependent ℚ (Sum.elim d (flat V)))
    (c : critical (ray d V) X) (f : critical (ray d V) Z)
    (t : q < 0) (x : low q X) (w : Shape d base (part q X))
    (b : low ((1-q)/2) (X-Z)) : X = Z := by
  exact eigen_unique c f (mono_low 1 V) one_pos (by rw [part_mono]; exact a) t x
    (AlgBridge.sq_phase true) w.eigen b

/-- Once a prefix is supported on the lattice and covers the separation
cutoff, every later coefficient is forced to stay on the same lattice. -/
theorem no_late_ramification (a : AlgebraicIndependent ℚ (Sum.elim d (flat V)))
    (c : critical (ray d V) X) (t : q < 0) (x : low q X) (w : Shape d base (part q X))
    (b : low ((1-q)/2) (X-Z)) (z : rot^[s] Z = Z) : lattice s X := by
  have f : X = rot^[s] X := by
    apply determines a c (rotate c _) t x w
    apply low_iff.mpr
    intro r e
    have y := low_iff.mp b r e
    rw [part_sub,sub_eq_zero] at y
    have k := congrArg (part r) z
    rw [iter] at k
    rw [part_sub,iter,y,k,sub_self]
  intro i j r n
  have l := congrArg (part r) f.symm
  rw [iter] at l
  have e : phase ((s:ℚ)*r) * (X i j).coeff r = (X i j).coeff r :=
    congrArg (fun B => B i j) l
  exact (phase_one_iff _).mp (mul_right_cancel₀ n (e.trans (one_mul _).symm))

theorem prefix_injective (a : AlgebraicIndependent ℚ (Sum.elim d (flat V)))
    (h : 0 < s) (g : 0 < k) (m : s + 3*k ≤ 2*N)
    (c : critical (ray d V) X) (f : critical (ray d V) Z)
    (x : low (pole s k) X) (y : low (pole s k) Z)
    (w : Shape d base (part (pole s k) X)) (u : lattice s X) (v : lattice s Z)
    (b : sample s k N X = sample s k N Z) : X = Z := by
  have i := head_sample h x u N
  rw [b] at i
  have t := (head_sample h y v N).sub i
  rw [sub_sub_sub_cancel_left] at t
  exact determines a c f (pole_neg h g) x w (t.mono (cutoff h m))

#print axioms no_late_ramification
#print axioms prefix_injective

end SP03.Series.EscapeCeil.Grid
end
