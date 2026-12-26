module
public import SP03.SymCompressPencil

/-! A single-sector recurrence suffices once that sector has been generated
over invariant linear forms. The final span may be any stable space. -/
@[expose] public section
noncomputable section
namespace SP03.SymmetricCut.Compressed.Pencil
open Matrix Series Series.Gauge.Plane Series.Gauge.Plane.Pole
open PrimeFiber PrimeLift Compress MvPolynomial Module Place Window

set_option maxHeartbeats 2000000
variable {K A I J σ : Type} [Field K] [CommRing A] [Algebra K A]
variable {g : I → A} {t : J → A} {U V : Submodule K A}

theorem stable_of_step (h : step g U ≤ U) : stable g U := by
  intro i y hy
  exact h (Submodule.mem_sup_right (le_iSup (fun j : I => U.map
    (LinearMap.mulLeft K (g j))) i ⟨y,hy,rfl⟩))

theorem pencil_span (recurrence : step g U ≤ step t U) : hull g U ≤ hull t U := by
  apply hull_le (base_le t U)
  intro i
  apply extend_mul
  intro y hy
  exact step_hull t U (recurrence (Submodule.mem_sup_right (le_iSup (fun j : I =>
    U.map (LinearMap.mulLeft K (g j))) i ⟨y,hy,rfl⟩)))

theorem pencil_stop (recurrence : step g U ≤ step t U) (l : U ≤ V) (s : stable t V) :
    hull g U ≤ V := (pencil_span recurrence).trans (hull_le l s)

variable (q : MvPolynomial σ K →ₐ[K] A) (P : A →ₗ[K] A)
def piece (d : ℕ) := (F q d).map P

theorem piece_mono : Monotone (piece q P) :=
  fun _ _ h => Submodule.map_mono (F_mono q h)

theorem piece_step (linear : ∀ i, g i ∈ F q 1)
    (comm : ∀ i y, P (g i*y) = g i*P y) (d : ℕ) :
    step g (piece q P d) ≤ piece q P (d+1) := by
  apply sup_le (piece_mono q P (Nat.le_succ d))
  apply iSup_le
  rintro i _ ⟨_,⟨y,hy,rfl⟩,rfl⟩
  exact ⟨_,F_linear q (linear i) hy,comm i y⟩

/-- The generator set g may consist of all eleven invariant forms. The
smaller set t may consist of just one. Only the requested sector occurs. -/
theorem one_sector {r d : ℕ} (rd : r ≤ d)
    (linear : ∀ i, g i ∈ F q 1) (comm : ∀ i y, P (g i*y) = g i*P y)
    (gen : LinearMap.range P ≤ hull g (piece q P r))
    (recurrence : piece q P (d+1) ≤ step t (piece q P d)) :
    LinearMap.range P ≤ hull t (piece q P d) :=
  gen.trans ((hull_le ((piece_mono q P rd).trans (base_le g _)) (hull_stable g _)).trans
    (pencil_span ((piece_step q P linear comm d).trans recurrence)))

theorem one_sector_finish {r d m : ℕ} (rd : r ≤ d) (dm : d ≤ m)
    (linear : ∀ i, g i ∈ F q 1) (comm : ∀ i y, P (g i*y) = g i*P y)
    (gen : LinearMap.range P ≤ hull g (piece q P r))
    (recurrence : piece q P (d+1) ≤ step t (piece q P d))
    (stop : stable t (piece q P m)) :
    LinearMap.range P = piece q P m := by
  apply le_antisymm
  · exact (one_sector q P rd linear comm gen recurrence).trans
      (hull_le (piece_mono q P dm) stop)
  rintro _ ⟨y,_,rfl⟩
  exact ⟨y,rfl⟩

/-- In the special algebra a bound on the rank of the projector suffices
for the prime specialization theorem, without requiring reducedness. -/
theorem rank_at_most {z : Label → K} (T : AlgebraAt (data z) →ₗ[K] AlgebraAt (data z))
    (cut : ∀ p, T (cls (data z) p) = cls (data z) (Place.cut K p))
    {n : ℕ} (W : Submodule K (AlgebraAt (data z))) [Module.Finite K W]
    (inW : LinearMap.range T ≤ W) (dim : finrank K W ≤ n) :
    RankAtMost (data z) n := by
  let e := Module.finBasis K W
  let w (i : Fin n) : AlgebraAt (data z) := if h : i.val < finrank K W then e ⟨i.val,h⟩ else 0
  choose b hb using fun i => Ideal.Quotient.mkₐ_surjective K (PrimeFiber.ideal (data z)) (w i)
  refine ⟨b,fun p => ?_⟩
  rw [← cut]
  obtain ⟨y,hy⟩ := e.mem_submodule_iff'.mp (inW ⟨cls (data z) p,rfl⟩)
  rw [hy]
  refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
  exact Submodule.subset_span ⟨i.castLE dim,(hb _).trans (by simp [w])⟩

#print axioms one_sector
#print axioms one_sector_finish
#print axioms rank_at_most

end SP03.SymmetricCut.Compressed.Pencil
end
