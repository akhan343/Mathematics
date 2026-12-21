module
public import SP03.OddRecurrence
public import SP03.OddPole

/-! An all-rank identity and a terminating rank formula for the correction term. -/
@[expose] public section
noncomputable section
namespace SP03.Odd
open Matrix PrimeFiber PrimeLift Module


open Series.Gauge.Plane.Pole Matching
namespace Recursion
variable {n : ℕ}

abbrev remainder (w : Weights n) := finrank ℂ (sign w).odd

variable {w : Weights n}
theorem degree (a : AlgebraicIndependent ℚ w) :
    edDegree (n+1) = 4*edDegree n + 2*remainder w := by
  obtain ⟨r,f,g⟩ := facts a
  let := r
  let := f
  rw [Nat.add_comm n,← g,(sign w).length (fixed_regular a),fixed_size a]

theorem invariant_size {v : Weights n} (a : AlgebraicIndependent ℚ w)
    (b : AlgebraicIndependent ℚ v) : remainder w=remainder v := by
  have i := degree a
  have j := degree b
  omega

theorem formula (a : AlgebraicIndependent ℚ w) (k : ℕ) :
    GenericCount (n+1) (4*edDegree n+2*k) ↔
      ∃ d h, (sign w).gainAt (d+2) h=k ∧ (sign w).gainAt d (h+2)=k := by
  let := (facts a).2.1
  rw [generic_iff_degree,degree a,Nat.add_right_inj,Nat.mul_right_inj (by decide : 2≠0)]
  exact (sign w).complete k

def predicted (n : ℕ) := 2^(n*n+1)*(2^(2*n-1)-1)

theorem rec_pred (p : 1 ≤ n) :
    prediction (n+1)=4*prediction n + 2*predicted n := by
  have r : 2^(2*n-1) = (2^(2*n-1)-1 : ℕ)+1 :=
    (Nat.sub_add_cancel (by exact Nat.pow_pos (by decide))).symm
  unfold prediction predicted
  rw [show (n+1)*(n+1)=n*n+2+(2*n-1) by
        rw [add_assoc,show 2+(2*n-1)=2*n+1 by omega]
        ring,
    show 2*(n+1)-1=2*n-1+2 by omega,pow_add,pow_add,pow_add,pow_add]
  conv_lhs => lhs; rhs; rw [r]
  ring

theorem characterize :
    (∀ m, 1 ≤ m → GenericCount m (prediction m)) ↔
      ∀ n, 1 ≤ n → ∀ w : Weights n, AlgebraicIndependent ℚ w → remainder w=predicted n := by
  constructor
  · intro g n p w a
    have t := generic_iff_degree.mp (g (n+1) (by omega))
    rw [degree a,rec_pred p,generic_iff_degree.mp (g _ p)] at t
    omega
  intro g m l
  rw [generic_iff_degree]
  induction m, l using Nat.le_induction with
  | base => exact rank_one_degree
  | succ n p ih =>
    obtain ⟨w,h,_,_⟩ := independent_on_open (P:=fun _ : Weights n => True)
      ⟨1,one_ne_zero,fun _ _ => trivial⟩
    rw [degree h,ih,g n p w h,rec_pred p]

theorem four {v : Weights 3} (a : AlgebraicIndependent ℚ v) :
    GenericCount 4 31392 ↔ remainder v=14608 := by
  rw [generic_iff_degree,degree a,Triple.Triangle.ed_three]
  omega

theorem compare {v : Weights 3} (a : AlgebraicIndependent ℚ v) {U : ComplexMat 4}
    (b : Sample Cut.support U) : remainder v=finrank ℂ (Split.part b) := by
  have r := degree a
  rw [Triple.Triangle.ed_three,show 3+1=4 by decide] at r
  have q := Split.degree b
  omega

end Recursion

end SP03.Odd
