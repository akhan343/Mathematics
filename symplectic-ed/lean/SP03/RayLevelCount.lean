module
public import SP03.RaySimple

/-! Counting the original scale-matrix pairs over a generic level by distinct roots. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Ray
open Matrix Gauge.Plane.Pole

open Polynomial
open scoped Polynomial.Bivariate
attribute [local instance 2000] HahnSeries.instAlgebra
variable {m : ℕ} {D : ComplexMat m} {s : F} {h : ℂ} {P : ℂ[X][Y]}

def Slice {L : Type} [Field L] (V : Mat m L) (h t : L) :=
  {w : L × Mat m L // critical (w.1 • V) w.2 ∧ value (w.1 • V) w.2=t+h*w.1^2}

theorem slice_equiv (a : AlgebraicIndependent ℚ (flat D)) (b : Realizes D P)
    (h : ℂ) : Nonempty (Slice (datum D) (HahnSeries.C h) parameter ≃
        Fin (levelPoly P h).natDegree) := by
  let S := Slice (datum D) (HahnSeries.C h) parameter
  have root (w : S) : (levelPoly P h).IsRoot w.val.1 := by
    have t := pair_trans w.property.1 w.property.2
    have j := w.property
    obtain ⟨φ,u⟩ := specialize_line a t
    obtain ⟨v,g⟩ := line_split a t u
    obtain ⟨i,k⟩ := v.surjective ⟨w.val.2,j.1⟩
    rw [IsRoot.def,level_at,b t u,g,valueProduct,eval_prod]
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    rw [eval_sub,eval_X,eval_C,k]
    exact sub_eq_zero.mpr j.2.symm
  let f : S → {s : F // (levelPoly P h).IsRoot s} := fun w => ⟨w.val.1,root w⟩
  have g : Function.Bijective f := by
    constructor
    · intro x y e
      apply Subtype.ext
      have u : x.val.1=y.val.1 := congrArg Subtype.val e
      refine Prod.ext u ?_
      have k := (solve_level a b (root_trans a b (root y))).mp (root y)
      exact k.unique (by rw [← u]; exact x.property) y.property
    intro s
    obtain ⟨Z,k,_⟩ := (solve_level a b (root_trans a b s.property)).mp s.property
    exact ⟨⟨(s.val,Z),k⟩,rfl⟩
  exact ⟨(Equiv.ofBijective f g).trans (scale_roots a b h).some⟩

theorem change_slice {K : Type} [Field K] [CharZero K] (V : Mat m K) (u v : K)
    (f : K ≃+* ℂ) : Nonempty (Slice V u v ≃ Slice (f.mapMatrix V) (f u) (f v)) := by
  let e : K × Mat m K ≃ ℂ × ComplexMat m := Equiv.prodCongr f.toEquiv f.mapMatrix.toEquiv
  refine ⟨Equiv.subtypeEquiv e ?_⟩
  rintro ⟨s,Z⟩
  change (critical (s • V) Z ∧ value (s • V) Z=v+u*s^2) ↔
    (critical (f s • f.mapMatrix V) (f.mapMatrix Z) ∧
     value (f s • f.mapMatrix V) (f.mapMatrix Z) = f v+f u*f s^2)
  have q : f.mapMatrix (s • V)=f s • f.mapMatrix V :=
    Matrix.ext fun i j => map_mul f s (V i j)
  have p : f (value (s • V) Z)=value (f.mapMatrix (s • V)) (f.mapMatrix Z) :=
    value_change f.toRingHom _ _
  rw [transport f,← q,← p,← map_pow,← map_mul,← map_add,f.injective.eq_iff]

def Joint (D : ComplexMat m) (t : ℂ) :=
  AlgebraicIndependent ℚ (fun i : Option (Entry m) => i.elim t (flat D))

theorem choose_model {t : ℂ} (a : AlgebraicIndependent ℚ (flat D)) (j : Joint D t) :
    ∃ f : F ≃+* ℂ, f.mapMatrix (datum D) = D ∧ f parameter=t := by
  obtain ⟨g⟩ := complex_model
  have n : g parameter ∉ Set.range (constantEmbedding g) := by
    rintro ⟨c,e⟩
    have y : (HahnSeries.C c:F)=parameter := g.injective e
    exact parameter_trans (y ▸ (isAlgebraic_algebraMap (A:=F) c : IsAlgebraic ℂ (HahnSeries.C c:F)))
  obtain ⟨φ,w⟩ := conjugate (Gauge.Plane.Pole.marked a (constantEmbedding g) n) j
  exact ⟨g.trans φ,Matrix.ext fun i j => w (some (i,j)),w none⟩


theorem Joint.independent {t : ℂ} (j : Joint D t) : AlgebraicIndependent ℚ (flat D) := by
  unfold Joint at j
  exact j.comp some (fun _ _ => Option.some.inj)

theorem scale_degree (a : AlgebraicIndependent ℚ (flat D)) (b : Realizes D P)
    (hm : 0<m) : (levelPoly P 0).natDegree = 2*edDegree m := by
  have z : shift P 0=P := by simp [shift]
  have w : (levelPoly P 0).natDegree = (Bivariate.swap P).natDegree := by
    rw [levelPoly,sectionAt,z]
    exact natDegree_map_eq_of_injective (f:=(aeval parameter).toRingHom)
      (transcendental_iff_injective.mp parameter_trans) _
  rw [w]
  obtain ⟨ψ,k⟩ := embed_data a
  have d (i) : (P.coeff i).natDegree≤2*(edDegree m-i) := by
    have e := squared_scale a (b.coefficient i)
    have l := degree_top a ψ k (P:=contract 2 (P.coeff i)) (i:=i) (by rw [e]; exact b.coefficient i)
    conv_lhs => rw [← e,natDegree_expand]
    omega
  apply le_antisymm
  · apply natDegree_le_iff_coeff_eq_zero.mpr
    intro n hn
    ext i
    rw [swap_coeff,coeff_zero,coeff_eq_zero_of_natDegree_lt (by have := d i; omega)]
  apply le_natDegree_of_ne_zero
  intro e
  have f := congrArg (fun A : Polynomial ℂ => A.coeff 0) e
  rw [swap_coeff,coeff_zero] at f
  have q := squared_scale a (b.coefficient 0)
  have r := degree_top a ψ k (P:=contract 2 (P.coeff 0)) (i:=0) (by rw [q]; exact b.coefficient 0)
  rw [← q,mul_comm,coeff_expand_mul (by decide : 0<2)] at f
  exact top_nonzero a hm ψ k (r.2.symm.trans f)

theorem generic_level {t : ℂ} (j : Joint D t) (hm : 0<m) :
    Nonempty (Slice D 0 t ≃ Fin (2*edDegree m)) := by
  obtain ⟨P,b⟩ := exists_pencil j.independent
  obtain ⟨f,k,c⟩ := choose_model j.independent j
  obtain ⟨e⟩ := change_slice (datum D) 0 parameter f
  rw [k,c,map_zero] at e
  obtain ⟨v⟩ := slice_equiv j.independent b 0
  rw [map_zero,scale_degree j.independent b hm] at v
  exact ⟨e.symm.trans v⟩

end SP03.Series.Ray
end
