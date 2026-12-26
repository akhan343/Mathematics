module
public import SP03.EscapeCeilExact
public import SP03.SymmetryBound

/-! Every pole on the base conic has a finite least denominator. The least
denominator is already visible on the short separating prefix. -/
@[expose] public section
noncomputable section
namespace SP03.Series.EscapeCeil.Grid
open Matrix Gauge.Plane.Pole DiagPhase DiagPhase.FlowPole DiagonalLoss Function
set_option maxHeartbeats 1200000
variable {d : I → ℂ} {V : M} {q : ℚ} {X : HF} {s k N L : ℕ}

theorem carry_step (x : Local d V) : Carry d base allOrders (rot^[1] x.val.val.val) := by
  obtain ⟨q,t,j,l,n,w⟩ := x.property
  have b : low q (rot^[1] x.val.val.val) := by
    apply low_iff.mpr
    intro r u
    rw [iter,low_iff.mp l _ u,smul_zero]
  have v : part q (rot^[1] x.val.val.val) ≠ 0 := by
    rw [iter]
    exact smul_ne_zero (Complex.exp_ne_zero _) n
  exact ⟨q,t,j,b,v,by rw [iter]; exact w.scale _⟩

def advance (x : Local d V) : Local d V :=
  ⟨⟨⟨_,rotate x.val.val.property 1⟩,by
    obtain ⟨q,_,j,_,v,_⟩ := carry_step x
    exact fun g => v (low_iff.mp g _ j)⟩,carry_step x⟩

theorem advance_injective : Injective (advance (d:=d) (V:=V)) := by
  intro x y h
  apply Subtype.ext
  apply Subtype.ext
  apply Subtype.ext
  exact turn.mapMatrix.injective (congrArg (fun z => z.val.val.val) h)

theorem advance_iter (x : Local d V) (n : ℕ) :
    (advance^[n] x).val.val.val = rot^[n] x.val.val.val := by
  induction n with
  | zero => rfl
  | succ n h =>
    rw [iterate_succ_apply',iterate_succ_apply',← h]
    rfl

theorem period_iff (x : Local d V) (n : ℕ) :
    IsPeriodicPt advance n x ↔ lattice n x.val.val.val := by
  constructor
  · intro h i j q ne
    have w := congrArg (part q) (advance_iter x n).symm
    rw [show advance^[n] x = x from h,iter] at w
    have e : phase ((n:ℚ)*q) * (x.val.val.val i j).coeff q = (x.val.val.val i j).coeff q :=
      congrArg (fun B => B i j) w
    exact (phase_one_iff _).mp (mul_right_cancel₀ ne (e.trans (one_mul _).symm))
  intro h
  apply Subtype.ext
  apply Subtype.ext
  apply Subtype.ext
  rw [advance_iter]
  apply part_ext
  intro q
  rw [iter]
  ext i j
  change phase _ * (x.val.val.val i j).coeff q = (x.val.val.val i j).coeff q
  by_cases z : (x.val.val.val i j).coeff q = 0
  · rw [z,mul_zero]
  rw [(phase_one_iff _).mpr (h i j q z),one_mul]

theorem least_period (a : AlgebraicIndependent ℚ d) (h : FreeRay d V) (x : Local d V) :
    ∃ s : ℕ, 0 < s ∧ s ≤ Nat.card (Local d V) ∧
      (∀ n : ℕ, lattice n x.val.val.val ↔ s ∣ n) := by
  let := esc_finite a h
  let := Fintype.ofFinite (Local d V)
  refine ⟨minimalPeriod advance x,
    minimalPeriod_pos_of_mem_periodicPts (advance_injective.mem_periodicPts x),
    by rw [Nat.card_eq_fintype_card]; exact minimalPeriod_le_card,?_⟩
  intro n
  rw [← period_iff]
  exact ⟨IsPeriodicPt.minimalPeriod_dvd,fun e => (isPeriodicPt_minimalPeriod _ _).trans_dvd e⟩

theorem local_cap (a : AlgebraicIndependent ℚ d) (h : FreeRay d V) :
    Nat.card (Local d V) ≤ 536867040 := by
  have g := rank_four_symmetry
  have b := degree_estimate a h
  omega

theorem pole_exists (p : 0<s) (t : q<0) (n : part q X ≠ 0) (b : lattice s X) :
    ∃ k : ℕ, 0<k ∧ q=pole s k := by
  have y : ∃ i j, (X i j).coeff q ≠ 0 := by
    by_contra! z
    exact n (Matrix.ext fun i j => z i j)
  obtain ⟨i,j,r⟩ := y
  obtain ⟨z,u⟩ := b i j _ r
  have g : z < 0 := by
    exact_mod_cast (show (z:ℚ)<0 by rw [← u]; exact mul_neg_of_pos_of_neg (by exact_mod_cast p) t)
  refine ⟨(-z).toNat,by omega,?_⟩
  have b' : -(((-z).toNat:ℕ):ℚ) = z := by
    exact_mod_cast (show -(((-z).toNat:ℕ):ℤ) = z by omega)
  rw [pole,b',← u,mul_comm (s:ℚ),mul_assoc,step_one p,mul_one]

/-- The support of the prefix has no positive denominator below s.
All tests concern only the zero pattern of the coefficient matrices. -/
def Primitive (s k : ℕ) (B : Fin N → M) :=
  ∀ m : ℕ, 0<m → m<s → ¬∀ i : Fin N, B i ≠ 0 → ∃ z : ℤ,
    (m:ℚ)*point s k i.val = (z:ℚ)

theorem primitive_iff (a : AlgebraicIndependent ℚ (Sum.elim d (flat V)))
    (z : Size s k N L) (u : Good d V s k X) :
    Primitive s k (sample s k N X) ↔ ∀ m : ℕ, 0<m → m<s → ¬lattice m X := by
  obtain ⟨c,x,_,w,f⟩ := u
  constructor
  · intro p m g b y
    apply p m g b
    intro i v
    by_contra e
    exact v (Matrix.ext fun j l => by_contra fun r => e (y j l _ r))
  intro p m g b y
  apply p m g b
  have j := head_sample z.period x f N
  have l := j.neg
  rw [neg_sub] at l
  apply no_late_ramification a c (pole_neg z.period z.depth) x w (l.mono (cutoff z.period z.width))
  apply part_ext
  intro r
  rw [iter]
  by_cases v : ∃ i : Fin N, r = point s k i.val
  · obtain ⟨i,rfl⟩ := v
    rw [at_point z.period]
    by_cases t : sample s k N X i = 0
    · rw [t,smul_zero]
    rw [(phase_one_iff _).mpr (y i t),one_smul]
  rw [off_grid _ _ _ _ v,smul_zero]

#print axioms least_period
#print axioms local_cap
#print axioms primitive_iff

end SP03.Series.EscapeCeil.Grid
end
