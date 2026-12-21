module
public import SP03.FlowPoleFixed

/-! A common ramification parameter and the scaled original critical equations. -/
@[expose] public section
noncomputable section
namespace SP03.Series.DiagPhase.FlowPole
open Matrix DiagonalLoss PrimeLift
set_option maxHeartbeats 2000000
variable {U X : HF} {D E : M} {q p : ℚ}

def tick (q : ℚ) : F := HahnSeries.single q 1

theorem root_pow (k : ℕ) : root ^ k = tick (k / 12) := by
  rw [root,HahnSeries.single_pow,one_pow,nsmul_eq_mul,tick,← mul_div_assoc,mul_one]

theorem tick_ne (q : ℚ) : tick q ≠ 0 := by
  intro h
  have a := congrArg (fun x : F => x.coeff q) h
  simp [tick] at a

theorem tick_low (p : ℚ) (x : low q X) : low (p+q) (tick p • X) := by
  have k : Lower p (tick p) := fun _ l => HahnSeries.coeff_single_of_ne l.ne
  exact fun i j => k.mul (x i j)

theorem tick_part (p : ℚ) (X : HF) : part p (tick p • X) = part 0 X := by
  ext i j
  change (HahnSeries.single p (1 : ℂ) * X i j).coeff p = _
  rw [HahnSeries.coeff_single_mul,sub_self,one_mul]
  rfl

theorem tick_cancel (q : ℚ) (X : HF) :
    tick q • (tick (-q) • X) = X := by
  ext i j : 1
  change HahnSeries.single q (1:ℂ) * (HahnSeries.single (-q) (1:ℂ) * X i j) = X i j
  rw [← mul_assoc,HahnSeries.single_mul_single,add_neg_cancel,one_mul,
     HahnSeries.single_zero_one,one_mul]

theorem tail (h : Jet U D E) :
    ∃ A : HF, low 0 A ∧ U = datum D + root^12 • datum E + root^24 • A := by
  let R := U-(datum D+mono 1 E)
  have a : low 2 R := h
  refine ⟨tick (-2) • R,?_,?_⟩
  · simpa using tick_low (-2) a
  rw [root_pow,root_pow,show ((12:ℕ):ℚ)/12=1 by norm_num,
    show ((24:ℕ):ℚ)/12=2 by norm_num,tick_cancel]
  change U=datum D+parameter • datum E+R
  rw [← step_eq,show R=U-(datum D+mono 1 E) from rfl,add_sub_cancel]

/-- Multiply the original equations for X/c by c squared, keeping the
symplectic constant term. -/
def homogenized {R : Type} [CommRing R] (c : R) (U X : Mat 4 R) :=
  eqs (c • U) X + (1-c^2) • (-Matrix.J (Fin 4) R)

theorem scale_eq {R : Type} [CommRing R] (c : R) (U X : Mat 4 R) :
    homogenized c U (c • X) = c^2 • eqs U X := by
  simp only [homogenized,eqs,← smul_sub,transpose_smul,Matrix.smul_mul,Matrix.mul_smul,
    smul_smul,sq,smul_add,sub_smul,one_smul]
  rw [smul_sub]
  abel

theorem homogenized_map {K L : Type} [CommRing K] [CommRing L] (f : K →+* L)
    (c : K) (V Z : Mat 4 K) :
    f.mapMatrix (homogenized c V Z) = homogenized (f c) (f.mapMatrix V) (f.mapMatrix Z) := by
  have j : f.mapMatrix (Matrix.J (Fin 4) K) = Matrix.J (Fin 4) L := by
    rw [RingHom.mapMatrix_apply,Matrix.map_J]
  have s (u : K) (A : Mat 4 K) : f.mapMatrix (u • A) = f u • f.mapMatrix A := by
    ext i l
    exact map_mul f u (A i l)
  rw [homogenized,homogenized,map_add,eqs_map,s,s,map_sub,map_pow,map_one,map_neg,j]

theorem unscale (p : ℚ) (h : homogenized (tick p) U X = 0) :
    critical U (tick (-p) • X) := by
  have t := scale_eq (tick p) U (tick (-p) • X)
  rw [tick_cancel,h,eq_comm] at t
  have k : eqs U (tick (-p) • X) = 0 := by
    ext i j : 1
    have h₀ : tick p ^ 2 * eqs U (tick (-p) • X) i j = 0 :=
      congrArg (fun A : HF => A i j) t
    exact (mul_eq_zero.mp h₀).resolve_left (pow_ne_zero _ (tick_ne p))
  obtain ⟨g⟩ := complex_model
  rw [Series.transport g U _,Gauge.Plane.Pole.complex_equations]
  exact (eqs_map g.toRingHom _ _).symm.trans (by rw [k,map_zero])

end SP03.Series.DiagPhase.FlowPole
end
