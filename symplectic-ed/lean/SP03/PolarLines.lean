module
public import SP03.PolarCover

/-! How a projective certificate over a splitting field controls every
direction over the residue field used in the nine-coordinate criterion. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Polar.Chart
open Matrix Gauge.Plane.Pole Cut PrimeFiber Module
variable {m r n p : ℕ} [Fact p.Prime] {K : Type} [Field K]
set_option maxHeartbeats 500000

structure Lines (S : Set (Entry m)) (U : Mat m K) (r n : ℕ) where
  Q : Mat m K → Fin r → K
  bound : Submodule K (Values m r K)
  small : finrank K bound ≤ n
  inside : ∀ Y, Cone S U Y → Y≠0 → Q Y≠0 ∧ product Y (Q Y) ∈ bound
  W : Fin n → Mat m K
  cone : ∀ i, Cone S U (W i)
  nz : ∀ i, W i≠0
  dual : Fin n → (Fin r → K) →ₗ[K] K
  interpolate : ∀ i j, dual i (Q (W j))=if i=j then 1 else 0
  left : ∀ i, Clean (W i)
  right : ∀ i, Clean (W i)ᵀ
  cubic : ∀ i, W i*Uᵀ*W i≠0

theorem Lines.exhaustive {S : Set (Entry m)} {U : Mat m K}
    (a : Lines S U r n) {Y : Mat m K} (c : Cone S U Y) (z : Y≠0) :
    ∃ i, ∃ x : K, x≠0 ∧ Y=x • a.W i :=
  cover a.W (a.Q ∘ a.W) a.nz a.dual a.interpolate a.bound a.small
    (fun i => (a.inside _ (a.cone i) (a.nz i)).2) z (a.inside _ c z).1 (a.inside _ c z).2

theorem Lines.sound {S : Set (Entry m)} {T : Mat m ℤ}
    (a : Lines S (liftZ T K) r n) (f : k p →+* K) : Chart.Check p S T := by
  intro Y h t
  have v := h.map f
  rw [lift_map] at v
  have u : f.mapMatrix Y≠0 :=
    fun w => t (Matrix.map_injective f.injective (w.trans (map_zero f.mapMatrix).symm))
  obtain ⟨i,x,d,e⟩ := a.exhaustive v u
  refine ⟨Clean.descend f (by rw [e]; exact (a.left i).scale d),Clean.descend f ?_,?_⟩
  · rw [show f.mapMatrix Yᵀ=(f.mapMatrix Y)ᵀ from rfl,e,transpose_smul]
    exact (a.right i).scale d
  intro q
  have z := congrArg f.mapMatrix q
  rw [map_mul,map_mul,show f.mapMatrix (liftZ T (k p))ᵀ=(f.mapMatrix (liftZ T (k p)))ᵀ
    from rfl,lift_map,e,Matrix.mul_smul,Matrix.smul_mul,Matrix.smul_mul,map_zero] at z
  exact a.cubic i ((smul_eq_zero.mp ((smul_eq_zero.mp z).resolve_left d)).resolve_left d)

end SP03.Series.Polar.Chart

namespace SP03.Series.Polar.Nine
open Matrix Gauge.Plane.Pole Cut PrimeFiber Module
variable {K : Type} [Field K]

theorem check_of_lines (f : k 1009 →+* K) (a : Chart.Lines support (liftZ datum K) 33 32) :
    Nine.Check := a.sound f

theorem lengths (f : k 1009 →+* K) (a : Chart.Lines support (liftZ datum K) 33 32)
    {D : ComplexMat 4} (s : Gauge.Plane.Pole.Sample support D) :
    Module.Finite ℂ (AlgebraAt D) ∧ finrank ℂ (AlgebraAt D)=edDegree 4 :=
  Chart.length (check_of_lines f a) supported s

end SP03.Series.Polar.Nine
end
