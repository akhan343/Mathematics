module
public import SP03.FlowPoleBiEval

/-! A bivariate polynomial divisibility certificate for a pole along a
polynomial arc. The denominator and the clearing factor are kept separate. -/
@[expose] public section
noncomputable section
namespace SP03.Series.DiagPhase.FlowPole
open Matrix DiagonalLoss Bi Function
set_option maxHeartbeats 2400000
variable {U : HF} {d : I → ℂ} {P : Data} {L V : M} {k n : ℕ}

/-- The correction is y=sT(s,y), with s=t^(1/12). The original solution
is s^(-k) (L+sN(s,y))/(1+sQ(s,y)). -/
structure Binary where
  T : Bi
  Q : Bi
  N : Table
  H : Bi
  power : ℕ

def Binary.rows (b : Binary) (P : Data) (L : M) (k : ℕ) :=
  homogenized (r^k * (1+r*b.Q)) (arc P) (cnst L + r • b.N)

def Binary.Valid (b : Binary) (P : Data) (L : M) (k : ℕ) : Prop :=
  ∀ i j, v-r*b.T ∣ (r^b.power * (1+r*b.H)) * b.rows P L k i j

theorem Binary.seed {b : Binary} (h : b.Valid P L k) :
    ∃ X : HF, critical (path P) X ∧ low (-(k:ℚ)/12) X ∧ part (-(k:ℚ)/12) X=L := by
  obtain ⟨y,a,t⟩ := solve b.T
  have nz : ev y (r^b.power * (1+r*b.H)) ≠ 0 := by
    rw [map_mul,map_pow,map_add,map_one,map_mul,ev_r,root_pow]
    exact mul_ne_zero (tick_ne _) (unit_inv (shift a b.H)).1
  have w : (ev y).mapMatrix (b.rows P L k) = 0 := by
    ext i j : 1
    obtain ⟨p,u⟩ := h i j
    have z := congrArg (ev y) u
    rw [map_mul,map_mul _ (v-r*b.T),map_sub,map_mul _ r,ev_v,ev_r,← t,sub_self,zero_mul] at z
    exact (mul_eq_zero.mp z).resolve_left nz
  rw [Binary.rows,homogenized_map,ev_arc,map_mul,map_pow,map_add,map_one,map_mul,ev_r,root_pow] at w
  rw [neg_div]
  exact unit_seed _ (shift a b.Q) (Bi.numerator a L b.N) w

structure BinaryFamily (d : I → ℂ) (P : Data) where
  L : Slot → M
  nonzero : ∀ i, L i ≠ 0
  fixed : ∀ i, AlgBridge.line (L (.inl i)) = AlgBridge.line (lead d i)
  moving : Injective (fun j => AlgBridge.line (L (.inr j)))
  certificates : ∀ i, ∃ c : Binary, c.Valid P (L i) (depth i)

theorem BinaryFamily.seeds (f : BinaryFamily d P) : FixedSeeds d (path P) := by
  have v (i : Slot) :
      ∃ X : HF, critical (path P) X ∧ low (rate i) X ∧ part (rate i) X=f.L i := by
    obtain ⟨c,h⟩ := f.certificates i
    rw [← rate_eq i]
    exact Binary.seed h
  choose X c l y using v
  have h (i : Slot) : initial X i = AlgBridge.line (f.L i) := by rw [initial,y]
  exact ⟨X,c,l,fun i => by rw [y]; exact f.nonzero i,fun i => (h _).trans (f.fixed i),
    fun i j e => f.moving ((h _).symm.trans (e.trans (h _)))⟩

theorem seeds_for_arc (e : PolynomialArc.Ends n U V)
    (h : ∀ P : Data, (∀ i j, (P i j).natDegree ≤ n) → path P = U →
      Nonempty (BinaryFamily d P)) : FixedSeeds d U := by
  choose p b t _ using e
  let P : Data := of p
  have z : path P = U := by
    ext i j : 1
    exact t i j
  obtain ⟨f⟩ := h P b z
  rw [← z]
  exact f.seeds

end SP03.Series.DiagPhase.FlowPole
end
