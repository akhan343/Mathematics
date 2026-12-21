module
public import SP03.FlowResidualTest

/-! A residual test yields exact polynomial equations for the correction. -/
@[expose] public section
noncomputable section
namespace SP03.Series.DiagPhase.Residual
open Matrix DiagonalLoss PrimeLift FlowPole
set_option maxHeartbeats 2500000

variable {R S : Type} [CommRing R] [CommRing S] {r : R} {k j : ℕ} {V Z : Mat 4 R}
theorem map_scaling {ι : Type} [Fintype ι] [DecidableEq ι] (f : R →+* S) (x : R)
    (A : Matrix ι ι R) : f.mapMatrix (x • A) = f x • f.mapMatrix A := by
  ext i l
  exact map_mul f x (A i l)

def Test.base (t : Test r k j V Z) (f : R →+* S) :
    Test (f r) k j (f.mapMatrix V) (f.mapMatrix Z) where
  D := f.mapMatrix t.D
  B := f.mapMatrix t.B
  C := f.mapMatrix t.C
  error := by
    have e := congrArg f.mapMatrix t.error
    rw [homogenized_map,map_scaling,map_mul,map_pow,map_pow,map_pow] at e
    exact e
  inverse := by
    have e := congrArg f.mapMatrix t.inverse
    rw [map_mul,jac_map,map_scaling,map_pow,map_scaling,map_pow,map_add,map_one,map_scaling] at e
    exact e

variable {U : Block} {L : M}

/-- Polynomial certificate with the prescribed leading matrix, before
substitution of any tail or correction. -/
structure JetTest (U : Block) (L : M) (k : ℕ) where
  j : ℕ
  A : Block
  test : Test s k j U (put L + s • A)

def JetTest.chart (t : JetTest U L k) : Chart where
  P := t.test.next correctionVar
  N := t.A + s^t.j • act t.test.B (correctionVar-t.test.D)
  power := 0
  unitTail := 0

theorem JetTest.rows (t : JetTest U L k) :
    homogenized (s^k) U (put L + s • t.chart.N) =
      (s^(t.j+1)*s^t.j) • (correctionVar-s • t.chart.P) := by
  simp only [chart,smul_add,smul_smul,← pow_succ',← add_assoc]
  exact t.test.identity correctionVar

theorem JetTest.valid {D E : M} (t : JetTest (FlowPole.input D E) L k) :
    t.chart.Valid D E L k := by
  intro i l
  rw [Chart.rows,t.rows,Matrix.smul_apply,smul_eq_mul]
  apply Ideal.mul_mem_left
  apply Ideal.mul_mem_left
  exact Ideal.subset_span ⟨(i,l),rfl⟩

theorem JetTest.seed {V₀ : HF} (t : JetTest U L k) (a : ∀ Y, (plug 0 Y).mapMatrix U = V₀)
    : ∃ X : HF, critical V₀ X ∧ low (-(k:ℚ)/12) X ∧ part (-(k:ℚ)/12) X=L := by
  have z : low 0 (0:HF) := by intro i l q h; simp
  obtain ⟨Y,⟨y,b⟩,_⟩ := FlowPole.correction z t.chart.P
  have sz {K : Type} [Field K] (r : K) : r • (0:Mat 4 K)=0 := smul_zero _
  have v := congrArg (plug 0 Y).mapMatrix t.rows
  rw [homogenized_map,map_pow,plug_s,root_pow,a,map_add,plug_put,plug_smul,plug_s,
      plug_smul,map_sub,plug_correction,plug_smul,plug_s,
      show (plug 0 Y).mapMatrix t.chart.P=atMat 0 Y t.chart.P from rfl,
      ← b,sub_self,sz] at v
  have w := scaled z y.1 t.chart.N
  unfold atMat at w
  rw [neg_div]
  refine ⟨_,unscale _ v,?_,?_⟩
  · have f := tick_low (-((k:ℚ)/12))
      ((datum_low L).add (w.mono (show (0:ℚ) ≤ 1/12 by norm_num)))
    rwa [add_zero] at f
  rw [tick_part,part_add,part_data,low_iff.mp w _ (by norm_num),add_zero]

end SP03.Series.DiagPhase.Residual
end
