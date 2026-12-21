module
public import SP03.OrbitSubstitute

/-! The two substitutions induce inverse algebra maps even without reduced fibers. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Gauge.Plane.Pole.Compress
open Matrix PrimeLift PrimeFiber MvPolynomial Module
variable {m : ℕ} {K : Type} [Field K]

namespace Chart
variable {U : Mat m K} (c : Chart U)

def down : AlgebraAt U →ₐ[K] c.RingOf :=
  Ideal.Quotient.liftₐ _ ((Ideal.Quotient.mkₐ K c.reducedIdeal).comp c.shrink)
    (fun x h => Ideal.Quotient.eq_zero_iff_mem.mpr (c.ideal_shrink x h))

def up [CharZero K] : c.RingOf →ₐ[K] AlgebraAt U :=
  Ideal.Quotient.liftₐ _ ((q U).comp c.expand) c.ideal_expand

def iso [CharZero K] : AlgebraAt U ≃ₐ[K] c.RingOf :=
  AlgEquiv.ofAlgHom c.down c.up
    (by
      apply AlgHom.ext
      intro x
      obtain ⟨p,rfl⟩ := Ideal.Quotient.mkₐ_surjective K c.reducedIdeal x
      change Ideal.Quotient.mk c.reducedIdeal (c.shrink (c.expand p))=_
      rw [shrink_expand]
      rfl)
    (by
      apply AlgHom.ext
      intro x
      obtain ⟨p,rfl⟩ := Ideal.Quotient.mkₐ_surjective K (PrimeFiber.ideal U) x
      exact c.expand_shrink p)

theorem dimension [CharZero K] :
    finrank K c.RingOf=finrank K (AlgebraAt U) :=
  c.iso.toLinearEquiv.finrank_eq.symm

theorem length (t : Chart (sparse m)) :
    finrank (Coeff m) t.RingOf=edDegree m :=
  t.dimension.trans (sparse_dimension m)

theorem finite (t : Chart (sparse m)) : Module.Finite (Coeff m) t.RingOf := by
  apply Module.finite_of_finrank_pos
  rw [t.length]
  exact (degree_bounds m).1

theorem criterion (t : Chart (sparse m)) (n : ℕ) :
    GenericCount m n ↔ finrank (Coeff m) t.RingOf=n := by
  rw [t.length,generic_iff_degree]

open Window

theorem line_times {d : ℕ} {p : Small m K} (h : p∈words (Reduced m) K d) (v : Reduced m → K) :
    line m K v * p ∈ words (Reduced m) K (d+1) := by
  change (∑ i, v i • (X i : Small m K)) * p ∈ _
  rw [Finset.sum_mul]
  exact Submodule.sum_mem _ (fun i _ => by rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ (times h i))

theorem preserve (d : ℕ) {p : PrimeFiber.Pol m K} (h : p∈words (Entry m) K d) :
    c.shrink p ∈ words (Reduced m) K d := by
  change p ∈ steps _ d at h
  induction d generalizing p with
  | zero =>
    obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp h
    rw [map_smul,map_one]
    exact Submodule.smul_mem _ _ (one_word 0)
  | succ d ih =>
    let T := (words (Reduced m) K (d+1)).comap c.shrink.toLinearMap
    have a : words (Entry m) K d ≤ T :=
      fun _ q => increasing _ (Nat.le_succ _) (ih q)
    have b : words (Entry m) K (d+1) ≤ T := by
      apply grow_le a
      intro i x k
      change c.shrink (X i*x) ∈ words (Reduced m) K (d+1)
      rw [map_mul,show c.shrink (X i) = _ from aeval_X _ _]
      exact line_times (ih k) _
    exact b h

theorem quadratic (t : Chart (sparse m)) (d : ℕ) (i : Entry m) :
    t.rows i ∈ words (Reduced m) (Coeff m) (d+2) :=
  t.preserve _ (sparse_two_steps d i)

end Chart

theorem half_size (m : ℕ) :
    ∃ c : Chart (sparse m), Fintype.card (Reduced m)=2*m*m ∧
      (∀ i, c.rows i ∈ Window.words (Reduced m) (Coeff m) 2) ∧
      Module.Finite (Coeff m) c.RingOf ∧ GenericCount m (finrank (Coeff m) c.RingOf) := by
  obtain ⟨c⟩ := sparse_chart m
  exact ⟨c,Fintype.card_fin _,c.quadratic 0,c.finite,(c.criterion _).mpr rfl⟩

theorem rank_four :
    Fintype.card (Param 4)=16 ∧ Fintype.card (Entry 4)=64 ∧
    Fintype.card (Reduced 4)=32 ∧ Nonempty (Chart (sparse 4)) ∧
      ∀ t : Chart (sparse 4), Module.Finite (Coeff 4) t.RingOf ∧
        (∀ i, t.rows i ∈ Window.words (Reduced 4) (Coeff 4) 2) ∧
        GenericCount 4 (finrank (Coeff 4) t.RingOf) :=
  ⟨rank_four_reduction.1,by simp [Entry,Idx],Fintype.card_fin _,sparse_chart _,
    fun t => ⟨t.finite,t.quadratic 0,(t.criterion _).mpr rfl⟩⟩

end SP03.Series.Gauge.Plane.Pole.Compress
end
