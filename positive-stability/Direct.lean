import MF31
open Matrix MF31
variable {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
theorem direct_stability : Stable A ↔
    ∀ z : ℂ, (∃ v : Fin n → ℂ, v ≠ 0 ∧
      (A.map (algebraMap ℝ ℂ)) *ᵥ v = z • v) → 0 < z.re := by
  apply forall_congr'
  intro z
  refine imp_congr ?_ Iff.rfl
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot, Matrix.eval_charpoly,
      Matrix.scalar_apply, ← Matrix.smul_one_eq_diagonal, ← Matrix.exists_mulVec_eq_zero_iff]
  simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero, eq_comm]
theorem direct_powers : IsP2 A ↔
    ∀ s : Finset (Fin n), s.Nonempty →
      0 < (A.submatrix (Subtype.val : s → Fin n) Subtype.val).det ∧
      0 < (Matrix.of (fun i j : s => ∑ k : Fin n, A i k * A k j)).det := by
  constructor
  · exact fun h s hs => ⟨h.1 s hs, h.2 s hs⟩
  · exact fun h => ⟨fun s hs => (h s hs).1, fun s hs => (h s hs).2⟩
theorem direct_four (B : Matrix (Fin 4) (Fin 4) ℝ)
    (h : ∀ s : Finset (Fin 4), s.Nonempty →
      0 < (B.submatrix (Subtype.val : s → Fin 4) Subtype.val).det ∧
      0 < (Matrix.of (fun i j : s => ∑ k : Fin 4, B i k * B k j)).det)
    (z : ℂ) (v : Fin 4 → ℂ) (hv : v ≠ 0)
    (he : (B.map (algebraMap ℝ ℂ)) *ᵥ v = z • v) : 0 < z.re :=
  (direct_stability B).mp (stability_four B ((direct_powers B).mpr h)) z ⟨v, hv, he⟩
#print axioms direct_four
theorem direct_conjecture : Conjecture ↔
    ∀ (m : ℕ), 0 < m → ∀ B : Matrix (Fin m) (Fin m) ℝ,
    (∀ s : Finset (Fin m), s.Nonempty →
      0 < (B.submatrix (Subtype.val : s → Fin m) Subtype.val).det ∧
      0 < (Matrix.of (fun i j : s => ∑ k : Fin m, B i k * B k j)).det) →
    ∀ (z : ℂ) (v : Fin m → ℂ), v ≠ 0 →
    (B.map (algebraMap ℝ ℂ)) *ᵥ v = z • v → 0 < z.re := by
  constructor
  · exact fun hc m hm B hp z v hv he =>
      (direct_stability B).mp (hc m hm B ((direct_powers B).mpr hp)) z ⟨v, hv, he⟩
  · intro hc m hm B hp
    apply (direct_stability B).mpr
    rintro z ⟨v, hv, he⟩
    exact hc m hm B ((direct_powers B).mp hp) z v hv he
#print axioms direct_conjecture

theorem direct_through_six (m : ℕ) (hm : m ≤ 6) (B : Matrix (Fin m) (Fin m) ℝ)
    (h : ∀ s : Finset (Fin m), s.Nonempty →
      0 < (B.submatrix (Subtype.val : s → Fin m) Subtype.val).det ∧
      0 < (Matrix.of (fun i j : s => ∑ k : Fin m, B i k * B k j)).det)
    (z : ℂ) (v : Fin m → ℂ) (hv : v ≠ 0)
    (he : (B.map (algebraMap ℝ ℂ)) *ᵥ v = z • v) : 0 < z.re :=
  (direct_stability B).mp (stability_through_six m hm B ((direct_powers B).mpr h)) z ⟨v, hv, he⟩
#print axioms direct_through_six
