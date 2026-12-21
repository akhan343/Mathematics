module
public import SP03.FlowPoleScale

/-! A finite algebraic certificate for a local pole, uniform in all higher coefficients. -/
@[expose] public section
noncomputable section
namespace SP03.Series.DiagPhase.FlowPole
open Matrix DiagonalLoss PrimeLift
set_option maxHeartbeats 2800000
variable {A Y U : HF} {D E L : M} {k : ℕ}

def s : Poly := MvPolynomial.X none
def tailVar : Block := of fun i j => MvPolynomial.X (some (.inl (i,j)))
def correctionVar : Block := of fun i j => MvPolynomial.X (some (.inr (i,j)))
def put (X : M) : Block := (MvPolynomial.C : ℂ →+* Poly).mapMatrix X

def input (D E : M) : Block := put D + s^12 • put E + s^24 • tailVar

/-- The normalized system is Y = sP(s,A,Y). The reconstructed pole is
s^(-k) (L+sN(s,A,Y)). A local unit is allowed when clearing denominators. -/
structure Chart where
  P : Block
  N : Block
  power : ℕ
  unitTail : Poly

def Chart.relations (c : Chart) : Ideal Poly :=
  Ideal.span (Set.range (fun i : Entry 4 => (correctionVar-s • c.P) i.1 i.2))

def Chart.rows (c : Chart) (D E L : M) (k : ℕ) :=
  homogenized (s^k) (input D E) (put L + s • c.N)

/-- A certificate over the polynomial ring in one scale parameter and two
matrices of indeterminates. This statement has no series or counting hypothesis. -/
def Chart.Valid (c : Chart) (D E L : M) (k : ℕ) : Prop :=
  ∀ i j, s^c.power * (1+s*c.unitTail) * c.rows D E L k i j ∈ c.relations

theorem plug_s (A Y : HF) : plug A Y s = root := by
  rw [plug,s,MvPolynomial.eval₂Hom_X']; rfl

theorem plug_put (A Y : HF) (D : M) : (plug A Y).mapMatrix (put D) = datum D := by
  ext i j : 1
  change plug A Y (MvPolynomial.C (D i j)) = _
  rw [plug,MvPolynomial.eval₂Hom_C]
  rfl

theorem plug_tail (A Y : HF) : (plug A Y).mapMatrix tailVar = A := by
  ext i j : 1
  change plug A Y (MvPolynomial.X (some (.inl (i,j)))) = _
  rw [plug,MvPolynomial.eval₂Hom_X']
  rfl

theorem plug_correction (A Y : HF) : (plug A Y).mapMatrix correctionVar = Y := by
  ext i j : 1
  change plug A Y (MvPolynomial.X (some (.inr (i,j)))) = _
  rw [plug,MvPolynomial.eval₂Hom_X']
  rfl

theorem plug_smul (A Y : HF) (v : Poly) (Q : Block) :
    (plug A Y).mapMatrix (v • Q) = plug A Y v • (plug A Y).mapMatrix Q := by
  ext i j : 1
  exact map_mul (plug A Y) v (Q i j)

theorem plug_data (D E : M) (A Y : HF) :
    (plug A Y).mapMatrix (input D E) =
    datum D + root^12 • datum E + root^24 • A := by
  rw [input,map_add,map_add,plug_smul,plug_smul,plug_put,plug_put,plug_tail,
    map_pow,map_pow,plug_s]

theorem vanish (c : Chart) (sol : Y = root • atMat A Y c.P) :
    c.relations ≤ RingHom.ker (plug A Y) := by
  rw [Chart.relations,Ideal.span_le]
  rintro _ ⟨⟨i,j⟩,rfl⟩
  rw [SetLike.mem_coe,RingHom.mem_ker]
  have v : (plug A Y).mapMatrix (correctionVar-s • c.P) = 0 := by
    rw [map_sub,plug_correction,plug_smul,plug_s,sub_eq_zero]
    exact sol
  exact congrArg (fun X : HF => X i j) v

theorem unit_nonzero (a : low 0 A) (y : low 0 Y) (P : Poly) :
    plug A Y (1+s*P) ≠ 0 := by
  rw [map_add,map_one,map_mul,plug_s]
  intro h
  have v := (root_order.mul (poly_low a y P)) 0 (by norm_num)
  rw [show root * plug A Y P = -1 from eq_neg_of_add_eq_zero_right h] at v
  simp at v

theorem Chart.specialize {c : Chart} (t : c.Valid D E L k) (a : low 0 A)
    (y : low 0 Y) (sol : Y = root • atMat A Y c.P) :
    homogenized (tick (k/12)) (datum D + root^12 • datum E + root^24 • A)
      (datum L + root • atMat A Y c.N) = 0 := by
  have g : (plug A Y).mapMatrix (c.rows D E L k) = 0 := by
    ext i j : 1
    have b := RingHom.mem_ker.mp (vanish c sol (t i j))
    have u : plug A Y (s^c.power) ≠ 0 := by
      rw [map_pow,plug_s,root_pow]
      exact tick_ne _
    rw [map_mul,map_mul] at b
    exact (mul_eq_zero.mp b).resolve_left (mul_ne_zero u (unit_nonzero a y _))
  rw [Chart.rows,homogenized_map,plug_data,map_add,plug_put,plug_smul,map_pow,plug_s,root_pow] at g
  exact g

theorem Chart.seed {c : Chart} (t : c.Valid D E L k) (h : Jet U D E) :
    ∃ X : HF, critical U X ∧ low (-(k:ℚ)/12) X ∧ part (-(k:ℚ)/12) X=L := by
  obtain ⟨A,a,rfl⟩ := tail h
  obtain ⟨Y,⟨y,sol⟩,_⟩ := correction a c.P
  have w := scaled a y.1 c.N
  rw [neg_div]
  refine ⟨_,unscale _ (Chart.specialize t a y.1 sol),?_,?_⟩
  · have v := tick_low (-((k:ℚ)/12))
      ((datum_low L).add (w.mono (show (0:ℚ) ≤ 1/12 by norm_num)))
    rwa [add_zero] at v
  · rw [tick_part,part_add,part_data,low_iff.mp w _ (by norm_num),add_zero]

end SP03.Series.DiagPhase.FlowPole
end
