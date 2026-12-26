module
public import SP03.SymCompressRank

/-! An augmented minor suffices. Include up to 3652 low-degree representatives
among the rows, and require full span two degrees later. Transferring only
the nonvanishing of this minor avoids any rank upper bound at a special fiber. -/
@[expose] public section
noncomputable section
namespace SP03.SymmetricCut.Compressed
open Matrix Series Series.Gauge.Plane Series.Gauge.Plane.Pole
open PrimeFiber PrimeLift Compress Window MvPolynomial Module

set_option maxHeartbeats 2000000
variable {x : Params} (c : Chart (data x)) {d k r : ℕ}

theorem cover (a : AlgebraicIndependent ℚ x) {V B : Rows32} [Module.Finite ℂ B]
    {f : Small →ₗ[ℂ] A x} (e : V.map f = jointAt x (d+2))
    (b : B.map f ≤ jointAt x d) (s : finrank ℂ B ≤ 3652) (w : V ≤ B ⊔ f.ker) :
    GenericCount 4 31392 := by
  let := (length a).1
  have u : jointAt x (d+2) ≤ B.map f := by
    rw [← e]
    rintro _ ⟨p,hp,rfl⟩
    obtain ⟨q,g,z,hz,t⟩ := Submodule.mem_sup.mp (w hp)
    exact ⟨q,g,by rw [← t,map_add,show f z = 0 from hz,add_zero]⟩
  have l : jointAt x d ≤ jointAt x (d+2) :=
    inf_le_inf (increasing_through x (Nat.le_add_right _ _)) le_rfl
  rw [exact_iff_joint a,border a (Submodule.finrank_mono (u.trans b))]
  exact (Submodule.finrank_mono (l.trans u)).trans ((Submodule.finrank_map_le _ _).trans s)

theorem augmented_rows (a : AlgebraicIndependent ℚ x) {R B : Rows32} [Module.Finite ℂ B]
    (z : valid c R) (b : B ≤ sector c d) (s : finrank ℂ B ≤ 3652)
    (w : sector c (d+2) ≤ B ⊔ R) : GenericCount 4 31392 :=
  cover a (sector_image c (d+2)) ((Submodule.map_mono b).trans (sector_image c d).le) s
    (w.trans (sup_le_sup le_rfl z))

/-- The rows may mix ordinary and recycled multiples with any other proven consequences.
The coefficient ring embeds in ℂ. A nonzero determinant over a residue ring
proves independence after that embedding. -/
theorem augmented_minor (a : AlgebraicIndependent ℚ x)
    {L K : Type} [CommRing L] [CommRing K]
    {v : Fin r → MvPolynomial (Reduced 4) L} {u : Fin r → Reduced 4 →₀ ℕ}
    (φ : L →+* ℂ) (inj : Function.Injective φ) (g : L →+* K)
    (nz : g (selected v u).det ≠ 0)
    {V : ℕ → Rows32} [Module.Finite ℂ (V (d+2))] {f : Small →ₗ[ℂ] A x}
    (im : ∀ n, (V n).map f = jointAt x n)
    (dim : finrank ℂ (V (d+2)) ≤ r) (w : Fin k → Small) (s : k ≤ 3652)
    (low : ∀ j, w j ∈ V d)
    (high : ∀ j, MvPolynomial.map φ (v j) ∈ V (d+2))
    (row : ∀ j, f (MvPolynomial.map φ (v j)) = 0 ∨
      MvPolynomial.map φ (v j) ∈ Submodule.span ℂ (Set.range w)) :
    GenericCount 4 31392 := by
  let B := Submodule.span ℂ (Set.range w)
  let W := Submodule.span ℂ (Set.range fun j => MvPolynomial.map φ (v j))
  let : Module.Finite ℂ B := Module.Finite.iff_fg.mpr (Submodule.fg_span (Set.finite_range w))
  have b : B ≤ V d := Submodule.span_le.mpr (by rintro _ ⟨j,rfl⟩; exact low j)
  have h : W ≤ V (d+2) := Submodule.span_le.mpr (by rintro _ ⟨j,rfl⟩; exact high j)
  have k' : finrank ℂ B ≤ k := (finrank_range_le_card (R:=ℂ) w).trans (Fintype.card_fin _).le
  have m : finrank ℂ W = r := (finrank_span_eq_card
    (independent_minor φ inj g nz)).trans (Fintype.card_fin r)
  have t : W = V (d+2) := Submodule.eq_of_le_of_finrank_le h (dim.trans m.ge)
  refine cover a (im (d+2)) ((Submodule.map_mono b).trans (im d).le) (k'.trans s) ?_
  rw [← t]
  apply Submodule.span_le.mpr
  rintro _ ⟨j,rfl⟩
  exact (row j).elim (fun y => Submodule.mem_sup_right (show _ ∈ f.ker from y))
    (fun y => Submodule.mem_sup_left y)

theorem sector_minor (a : AlgebraicIndependent ℚ x)
    {L K : Type} [CommRing L] [CommRing K]
    {v : Fin r → MvPolynomial (Reduced 4) L} {u : Fin r → Reduced 4 →₀ ℕ}
    (φ : L →+* ℂ) (inj : Function.Injective φ) (g : L →+* K)
    (nz : g (selected v u).det ≠ 0)
    (dim : finrank ℂ (sector c (d+2)) ≤ r) (w : Fin k → Small) (s : k ≤ 3652)
    (low : ∀ j, w j ∈ sector c d)
    (high : ∀ j, MvPolynomial.map φ (v j) ∈ sector c (d+2))
    (row : ∀ j, read c (MvPolynomial.map φ (v j)) = 0 ∨
      MvPolynomial.map φ (v j) ∈ Submodule.span ℂ (Set.range w)) :
    GenericCount 4 31392 :=
  augmented_minor a φ inj g nz (sector_image c) dim w s low high row

/-- In the full monomial basis the rows can include the other seven signs,
using the defects of the scaled projection. This eliminates the need for
a separate proof of the sector dimension. -/
def testMap := (read c).toLinearMap.comp (project32 c)

theorem testMap_image (n : ℕ) :
    (words (Reduced 4) ℂ n).map (testMap c) = jointAt x n := by
  rw [testMap,Submodule.map_comp]
  exact sector_image c n

theorem defect_zero (p : Small) :
    testMap c ((8:ℂ) • p - project32 c p) = 0 := by
  rw [testMap,LinearMap.comp_apply,map_sub,map_smul,project32_twice,sub_self,map_zero]

theorem relation_zero (p : Small) (h : read c p = 0) : testMap c p = 0 := by
  change read c (project32 c p) = 0
  simp only [read_project,h,anti,map_zero,sub_zero]

theorem full_minor (a : AlgebraicIndependent ℚ x)
    {L K : Type} [CommRing L] [CommRing K]
    {v : Fin r → MvPolynomial (Reduced 4) L} {u : Fin r → Reduced 4 →₀ ℕ}
    (φ : L →+* ℂ) (inj : Function.Injective φ) (g : L →+* K)
    (nz : g (selected v u).det ≠ 0)
    (dim : Nat.choose (32+(d+2)) (d+2) ≤ r) (w : Fin k → Small) (s : k ≤ 3652)
    (low : ∀ j, w j ∈ words (Reduced 4) ℂ d)
    (high : ∀ j, MvPolynomial.map φ (v j) ∈ words (Reduced 4) ℂ (d+2))
    (row : ∀ j, testMap c (MvPolynomial.map φ (v j)) = 0 ∨
      MvPolynomial.map φ (v j) ∈ Submodule.span ℂ (Set.range w)) :
    GenericCount 4 31392 := by
  let : Module.Finite ℂ (words (Reduced 4) ℂ (d+2)) := Module.Finite.iff_fg.mpr (fg_words _)
  have n : finrank ℂ (words (Reduced 4) ℂ (d+2)) ≤ r := by
    have e := Compress.size (ι:=Reduced 4) (K:=ℂ) (d+2)
    rw [Fintype.card_fin] at e
    exact e.trans dim
  exact augmented_minor a φ inj g nz (testMap_image c) n w s low high row

#print axioms augmented_rows
#print axioms sector_minor
#print axioms full_minor

end SP03.SymmetricCut.Compressed
end
