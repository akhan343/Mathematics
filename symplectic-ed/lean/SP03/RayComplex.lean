module
public import SP03.RayDefect

/-! Exact counts at exceptional quadratic levels over the complex numbers. Only the data and the intercept are required to be jointly independent. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Ray
open Matrix Gauge.Plane.Pole

variable {m : ℕ} {D Z : ComplexMat m} {t : ℂ}

theorem relabel_centres (a : AlgebraicIndependent ℚ (flat D)) (g : ℂ →+* ℂ)
    (w : g.mapMatrix D=D) (c : central D Z) :
    ∃ V, central D V ∧ V.rank=Z.rank ∧ g (value D V)=value D Z := by
  let A := Centre D Z.rank
  have b (x : A) : central D (g.mapMatrix x.val) := by
    have q := change_centre D x.val (RingHom.id ℂ) g x.property.1
    rwa [w] at q
  let u (x : A) : A :=
    ⟨_,b x,by rw [RingHom.mapMatrix_apply,Matrix.rank_map]; exact x.property.2⟩
  have e : Function.Injective u :=
    fun _ _ h => Subtype.ext (Matrix.map_injective g.injective (congrArg Subtype.val h))
  let := Fintype.ofEquiv _ (centre_spec a Z.rank).some.symm
  obtain ⟨y,k⟩ := (Finite.surjective_of_injective e) ⟨Z,c,rfl⟩
  refine ⟨y.val,y.property.1,y.property.2,?_⟩
  rw [value_change,w,show g.mapMatrix y.val=Z from congrArg Subtype.val k]

theorem exceptional_level (j : Joint D t) (c : central D Z) :
    ∃ n, Nonempty (Slice D (value D Z) t ≃ Fin n) ∧
      n + dropAt m Z.rank = 2*edDegree m := by
  obtain ⟨P,b⟩ := exists_pencil j.independent
  obtain ⟨f,k,u⟩ := choose_model j.independent j
  obtain ⟨V,q,w,e⟩ := relabel_centres j.independent (constantEmbedding f) k c
  obtain ⟨v⟩ := slice_equiv j.independent b (value D V)
  obtain ⟨r⟩ := change_slice (datum D) (HahnSeries.C (value D V)) parameter f
  rw [k,u,show f (HahnSeries.C (value D V))=value D Z from e] at r
  refine ⟨_,⟨r.symm.trans v⟩,?_⟩
  rw [← w]
  exact defect_at j.independent b q

theorem origin_level (j : Joint D t) (hm : 0<m) :
    ∃ n, Nonempty (Slice D (pairing D D) t ≃ Fin n) ∧ n+2^m=2*edDegree m := by
  have c : central D 0 := by simp [central,side,pairing]
  have b := exceptional_level j c
  rw [dropAt,rank_zero,ite_eq_right (Ne.symm hm.ne'),tsub_zero] at b
  have e : value D 0=pairing D D := by
    rw [value,zero_sub,pairing,pairing,transpose_neg,Matrix.neg_mul,Matrix.mul_neg,neg_neg]
  rwa [e] at b

end SP03.Series.Ray
end
