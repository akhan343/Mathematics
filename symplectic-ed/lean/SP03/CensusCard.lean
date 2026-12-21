module
public import SP03.QuartetTail

/-! A distinct-point test with no regularity hypothesis on the unidentified points. -/
@[expose] public section
noncomputable section
namespace SP03.Triple.Census
open Matrix PrimeLift PrimeFiber Matching

open Series.Gauge.Plane.Pole
variable {m n : ℕ} {d : Idx m → ℂ}

abbrev Fiber (d : Idx m → ℂ) := {X // critical (diagonal d) X}

theorem sampled (h : m≤3) (v : AlgebraicIndependent ℚ d) :
    Sample (Series.Gauge.Plane.Pole.positions m) (diagonal d) := by
  have p (i j : Idx m) : (i,j) ∈ Series.Gauge.Plane.Pole.positions m ↔ i=j := by
    rw [position_iff]
    have b := (Pencil.halfIdx i).isLt
    exact or_iff_left (fun t => (Nat.not_le_of_lt (b.trans_le h)) t.1)
  constructor
  · intro i j g
    exact diagonal_apply_ne _ (fun z => g ((p i j).mpr z))
  let k (x : Series.Gauge.Plane.Pole.Param m) := x.val.1
  have e (x : Series.Gauge.Plane.Pole.Param m) : x.val.1=x.val.2 := (p _ _).mp x.property
  have t : Function.Injective k := fun i j w =>
    Subtype.ext (Prod.ext w ((e i).symm.trans (w.trans (e j))))
  have eq : (fun a : Series.Gauge.Plane.Pole.Param m => flat (diagonal d) a.val)=d ∘ k := by
    funext i
    change diagonal d i.val.1 i.val.2=d i.val.1
    rw [← e i,diagonal_apply_eq]
  exact eq.symm ▸ (v.comp _ t : AlgebraicIndependent ℚ (d ∘ k))

theorem interpolation_bound {U : ComplexMat m} (x : Fin n → ComplexMat m)
    (j : Function.Injective x) (g : ∀ i, critical U (x i))
    [Module.Finite ℂ (AlgebraAt U)] : n≤Module.finrank ℂ (AlgebraAt U) := by
  let F : Pol m ℂ →ₐ[ℂ] (Fin n → ℂ) :=
    AlgHom.pi (fun i => MvPolynomial.aeval (PrimeFiber.entries (x i)) : Fin n → Pol m ℂ →ₐ[ℂ] ℂ)
  have v : ∀ z ∈ ideal U, F z=0 := by
    intro z a
    exact funext fun i => mem_zero (Asym.zero_iff.mp (g i)) a
  let f := Ideal.Quotient.liftₐ (ideal U) F v
  have b : Function.Surjective f := by
    intro w
    obtain ⟨p,h⟩ := interpolation (fun i => PrimeFiber.entries (x i)) (entries_injective.comp j) w
    exact ⟨Ideal.Quotient.mk (ideal U) p,funext fun i => h i⟩
  simpa using LinearMap.finrank_le_finrank_of_surjective (f:=f.toLinearMap) b

theorem finite_diag (h : m≤3) (v : AlgebraicIndependent ℚ d) : Finite (Fiber d) :=
  sample_finite (sampled h v) (sample_integral (sampled h v) (sparse_clear v))

theorem upper (h : m≤3) (v : AlgebraicIndependent ℚ d) : Nat.card (Fiber d) ≤ edDegree m := by
  let := finite_diag h v
  obtain ⟨u,b⟩ := sparse_length (sampled h v)
  let := u
  let f := (Finite.equivFin (Fiber d)).symm
  rw [← b]
  exact interpolation_bound (fun i => (f i).val)
    (Subtype.val_injective.comp f.injective) (fun i => (f i).property)

theorem lower (s : Supply m n) (h : m≤3) (v : AlgebraicIndependent ℚ d) :
    n ≤ Nat.card (Fiber d) := by
  let := finite_diag h v
  obtain ⟨X,x,g⟩ := s _ v
  let f (i) : Fiber d := ⟨X i,(g i).1⟩
  have b : Function.Injective f := fun i j e => x (congrArg Subtype.val e)
  simpa using Nat.card_le_card_of_injective f b

theorem equality (s : Supply m n) (h : m≤3) (v : AlgebraicIndependent ℚ d)
    (b : Nat.card (Fiber d) ≤ n) : GenericCount m n := by
  let := finite_diag h v
  obtain ⟨X,x,g⟩ := s _ v
  let f (i) : Fiber d := ⟨X i,(g i).1⟩
  have inj : Function.Injective f := fun i j e => x (congrArg Subtype.val e)
  let e := (Finite.equivFinOfCardEq (α:=Fiber d) (le_antisymm b (lower s h v)))
  have sur := Finite.surjective_of_injective (e.injective.comp inj)
  have r (Y) (t : critical (diagonal d) Y) : Function.Injective (linOp (diagonal d) Y) := by
    obtain ⟨i,u⟩ := sur (e ⟨Y,t⟩)
    have eq : X i=Y := congrArg Subtype.val (e.injective u)
    rw [← eq]; exact (g i).2
  obtain ⟨q⟩ := regular_specialization (D:=diagonal d)
    (fun h b => sample_integral (sampled ‹m≤3› v) (sparse_clear v) h b) r
  exact generic_iff_degree.mpr (Fin.equiv_iff_eq.mp ⟨q.symm.trans e⟩)

theorem card_small (h : m≤2) (v : AlgebraicIndependent ℚ d) :
    Nat.card (Fiber d)=edDegree m := by
  have k := upper (by omega) v
  have l := lower (diagonal_points m) (by omega) v
  interval_cases m
  · exact le_antisymm k ((symmetry_bound 0).trans l)
  · rw [rank_one_degree] at k ⊢; exact le_antisymm k l
  · rw [rank_two_degree] at k ⊢; exact le_antisymm k l

theorem three_iff {d : D} (v : AlgebraicIndependent ℚ d) :
    GenericCount 3 544 ↔ Nat.card (Fiber d)≤544 := by
  rw [generic_iff_degree]
  exact ⟨fun g => (upper (by decide) v).trans_eq g,
    fun b => generic_iff_degree.mp (equality Packets.three (by decide) v b)⟩

end SP03.Triple.Census
