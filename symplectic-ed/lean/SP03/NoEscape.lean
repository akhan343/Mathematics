module
public import SP03.Filtration
public import SP03.Independent

/-! Pole exclusion for the scalar degeneration. The data and all their
derivations are realized over the complex numbers. No input on orders,
factorization or tangent approximation is required. -/
@[expose] public section
noncomputable section
namespace SP03.Series
open HahnSeries Matrix
variable {m : ℕ}

def datum (U : ComplexMat m) : Mat m F := U.map C
def rescaled (U : ComplexMat m) : Mat m F := parameter⁻¹ • datum U

theorem nonzero : parameter ≠ 0 := HahnSeries.single_ne_zero one_ne_zero

theorem stationary {L : Type} [Field L] {U X : Mat m L} {s : L} (ne : s ≠ 0)
    (c : critical (s⁻¹ • U) X) :
    ∀ H, lie H → pairing (s • X - U) ((s • X)*H) = 0 := by
  intro H h
  have e : s • (s⁻¹ • U-X) = U-s • X := by
    rw [smul_sub,smul_inv_smul₀ ne]
  rw [← neg_sub,← e]
  have z := c.2 H h
  unfold pairing at z ⊢
  simp only [transpose_neg,transpose_smul,Matrix.smul_mul,neg_mul,Matrix.mul_smul,
    trace_neg,trace_smul,z,smul_zero,neg_zero]

theorem no_escape {U : ComplexMat m} (a : AlgebraicIndependent ℚ (flat U))
    {X : Mat m F} (c : critical (rescaled U) X) :
    ∀ i j (q : ℚ), q < 0 → ((parameter • X) i j).coeff q = 0 := by
  have E : differentiate 1 0 parameter = 1 * parameter := by rw [diff_parameter,map_one]
  have cu : md (differentiate 1 0) (datum U) = 0 := by
    ext i j : 1
    change differentiate 1 0 (C (U i j)) = 0
    rw [diff_C,zero_apply,map_zero]
  have h := no_pole_ordered order_laws ordered (fun _ k => k) p_mem E c.1
    (U:=datum U) (fun i j => C_mem (U i j)) (stationary nonzero c) cu
  have v : entries (band 0) (parameter • X) := by
    apply h _ (finite_order _)
    intro i j
    obtain ⟨d,g⟩ := independent_free a (flat (Matrix.single i j 1))
    refine ⟨differentiate 0 d,?_,by rw [diff_parameter,map_zero,zero_mul],diff_band _ _⟩
    ext k l : 1
    have eq : d (U k l) = Matrix.single i j (1:ℂ) k l := g (k,l)
    change differentiate 0 d (C (U k l)) = Matrix.single i j (1:F) k l
    rw [diff_C,eq,Matrix.single_apply,Matrix.single_apply]
    split <;> simp
  intro i j q hq
  exact band_iff.mp (v i j) q (by simpa)

end SP03.Series
end
