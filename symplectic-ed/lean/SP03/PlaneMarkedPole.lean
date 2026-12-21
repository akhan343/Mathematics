module
public import SP03.PlaneMarked

/-! Over an independent diagonal every entry of a rank-two center is algebraic over the diagonal field. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Gauge.Plane
open Matrix


namespace Pole
variable {m : ℕ} {f : Series.F ≃+* ℂ} {U Z V : Mat m Series.F} {p q : ℚ}

variable {X Y D R : ComplexMat m} {A B E H : Frame m ℂ} {d : Idx m → ℂ}

def constantEmbedding (f : F ≃+* ℂ) : ℂ →+* ℂ :=
  f.toRingHom.comp HahnSeries.C

theorem unbounded_parameter : ¬∀ q : ℚ, q<0 → (parameter⁻¹).coeff q=0 := by
  intro k
  have u := coeff_product (p:=1) (q:=0) (x:=parameter) (y:=parameter⁻¹)
    (fun r h => band_iff.mp p_mem r (by simpa)) k (r:=0) (by norm_num)
  rw [mul_inv_cancel₀ nonzero,HahnSeries.coeff_one] at u
  norm_num at u

theorem special_parameter (f : F ≃+* ℂ) :
    f parameter⁻¹ ∉ Set.range (constantEmbedding f) := by
  rintro ⟨c,e⟩
  have p : (HahnSeries.C c:F)=parameter⁻¹ := f.injective e
  apply unbounded_parameter
  rw [← p]
  exact fun r h => band_iff.mp (C_mem c) _ (by simpa)

theorem marked_impossible {i j : Idx m}
    (a : AlgebraicIndependent ℚ (fun l : Option (Idx m) => l.elim (Y i j) d))
    (h : central (diagonal d) Y) (r : Y.rank≤2) : False := by
  have b : AlgebraicIndependent ℚ d := a.comp some (Option.some_injective _)
  obtain ⟨f⟩ := complex_model
  obtain ⟨g,u⟩ := conjugate a (marked b (constantEmbedding f) (special_parameter f))
  let X := f.symm.mapMatrix (g.mapMatrix Y)
  have x : f.mapMatrix X=g.mapMatrix Y := Matrix.ext fun _ _ => f.apply_symm_apply _
  have t : f.mapMatrix (datum (diagonal d))=g.mapMatrix (diagonal d) := by
    ext k l
    by_cases e : k=l
    · subst l
      change f (HahnSeries.C (diagonal d k k))=g (diagonal d k k)
      rw [diagonal_apply_eq]
      exact (u (some k)).symm
    change f (HahnSeries.C (diagonal d k l))=g (diagonal d k l)
    rw [diagonal_apply_ne _ e,map_zero,map_zero,map_zero]
  have c : central (f.mapMatrix (datum (diagonal d))) (f.mapMatrix X) := by
    rw [t,x]
    exact change_centre (diagonal d) Y (RingHom.id ℂ) g.toRingHom h
  have p := no_escape b c ⟨datum_low _,part_data _⟩ (by rw [x,preserves_rank]; exact r)
  have v : X i j=parameter⁻¹ := f.symm_apply_eq.mpr (u none)
  apply unbounded_parameter
  rw [← v]
  exact p i j

theorem diagonal_algebraic (a : AlgebraicIndependent ℚ d)
    (h : central (diagonal d) Y) (r : Y.rank≤2) (i j : Idx m) :
    IsAlgebraic (Algebra.adjoin ℚ (Set.range d)) (Y i j) := by
  by_contra b
  exact marked_impossible ((a.option_iff_transcendental (Y i j)).mpr b) h r

end Pole

end SP03.Series.Gauge.Plane
end

