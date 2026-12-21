module
public import SP03.SteinSeparate

/-! The minimal polynomial of any diagonal coordinate is a complete univariate eliminant. -/
@[expose] public section
noncomputable section
namespace SP03.Stein
open Matrix
variable {m : ℕ}

open Module MvPolynomial
def coordinate (i : Fin m) := components m (some (i,i))
def eliminant (i : Fin m) := minpoly (Base m) (coordinate i)

theorem eliminant_root {b c d : Sq m} (φ : Base m →+* ℂ)
    (h : ∀ j, φ (variableAt m j)=entries b c d j)
    {w : Slot m → ℂ} (z : polys (rows b c d) w=0) (i : Fin m) :
    ((eliminant i).map φ).IsRoot (w (some (i,i))) := by
  let e := (MvPolynomial.eval w).comp (MvPolynomial.map φ)
  have k : ideal m ≤ RingHom.ker e := by
    apply Ideal.span_le.mpr
    rintro _ ⟨l,rfl⟩
    change MvPolynomial.eval w (MvPolynomial.map φ (symbolic m l))=0
    rw [congrFun (specialized h) l]
    exact congrFun z l
  let f := Ideal.Quotient.lift (ideal m) e (fun _ t => k t)
  have v : f.comp (algebraMap (Base m) (RingOf m))=φ := by
    ext1 x
    change e (C x)=_
    rw [show e=_ from rfl,RingHom.comp_apply,map_C,eval_C]
  have u : f (coordinate i)=w (some (i,i)) := by
    change e (X (some (i,i)))=_
    rw [show e=_ from rfl,RingHom.comp_apply,map_X,eval_X]
  have j := congrArg f (minpoly.aeval (Base m) (coordinate i))
  rw [Polynomial.aeval_def,Polynomial.hom_eval₂,v,u,map_zero] at j
  rwa [Polynomial.IsRoot.def,Polynomial.eval_map,eliminant]

theorem irreducible (i : Fin m) : Irreducible (eliminant i) := by
  let := (field m).toField
  have := finite_symbolic m
  exact minpoly.irreducible (IsIntegral.of_finite (Base m) (coordinate i))

theorem eliminant_degree (i : Fin m) : (eliminant i).natDegree=edDegree m := by
  classical
  obtain ⟨b,c,d,a⟩ := independent_blocks m
  obtain ⟨φ,h⟩ := embed a
  obtain ⟨e⟩ := zeros_count a
  let v (j : Fin (edDegree m)) := (e.symm j).val (some (i,i))
  have inj : Function.Injective v := fun _ _ k => e.symm.injective
    ((zeroEquiv b c d).injective (diagonal_injective a i k))
  have sub : Finset.univ.image v ⊆ ((eliminant i).map φ).roots.toFinset := by
    intro z hz
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hz
    exact Multiset.mem_toFinset.mpr
      ((Polynomial.mem_roots (Polynomial.map_ne_zero (irreducible i).ne_zero)).mpr
        (eliminant_root φ h (e.symm j).property i))
  have le := ((Finset.card_le_card sub).trans (Multiset.toFinset_card_le _)).trans
    (Polynomial.card_roots' _)
  rw [Finset.card_image_of_injective _ inj,Finset.card_univ,Fintype.card_fin,
    Polynomial.natDegree_map] at le
  have := finite_symbolic m
  exact le_antisymm ((minpoly.natDegree_le _).trans (symbolic_dimension m).le) le

theorem univariate (i : Fin m) :
    GenericCount m (eliminant i).natDegree ∧
    ∃ e : RingOf m ≃ₐ[Base m] AdjoinRoot (eliminant i), e (coordinate i)=AdjoinRoot.root (eliminant i) := by
  have := finite_symbolic m
  exact ⟨generic_iff_degree.mpr (eliminant_degree i).symm,
    present_of_degree (coordinate i) ((eliminant_degree i).trans (symbolic_dimension m).symm)⟩



def DiagonalTest (i : Fin m) (p : Polynomial (Base m)) :=
  ∃ w : Slot m → Polynomial (Base m),
    (∀ j, substitute p w (symbolic m j)=0) ∧
    AdjoinRoot.mk p (w (some (i,i)))=AdjoinRoot.root p
theorem diagonal_witness (i : Fin m) : DiagonalTest i (eliminant i) := by
  obtain ⟨e,k⟩ := (univariate i).2
  let j := Ideal.Quotient.mkₐ (Base m) (ideal m)
  let f := e.toAlgHom.comp j
  choose w t using fun l => AdjoinRoot.mk_surjective (f (X l))
  have z : substitute (eliminant i) w=f := by
    apply MvPolynomial.algHom_ext
    intro l
    rw [substitute,aeval_X]
    exact t l
  refine ⟨w,fun l => ?_,(t _).trans k⟩
  have u : j (symbolic m l)=0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨l,rfl⟩)
  rw [z,show f=_ from rfl,AlgHom.comp_apply,u,map_zero]

theorem diagonal_test_iff (i : Fin m) (n : ℕ) : GenericCount m n ↔
    ∃ p : Polynomial (Base m), 0 < p.natDegree ∧ p.natDegree=n ∧ DiagonalTest i p := by
  constructor
  · intro h
    exact ⟨_,(degree_bounds m).1.trans_eq (eliminant_degree i).symm,
      (eliminant_degree i).trans (generic_iff_degree.mp h),diagonal_witness i⟩
  · rintro ⟨p,s,rfl,w,z,t⟩
    apply Certificate.exact _ s
    exact ⟨w,X (some (i,i)),z,by rw [substitute,aeval_X]; exact t⟩

def Identity (i : Fin m) (p : Polynomial (Base m)) :=
  (p.map (pullback m)).eval (ds m i i)=0

theorem identity_iff (i : Fin m) (p : Polynomial (Base m)) :
    Identity i p ↔ eliminant i ∣ p := by
  obtain ⟨e,t⟩ := rational m
  have r : pullback m=e.symm.toRingHom.comp (coeff m) :=
    unique (pullback_spec m) (graph_action e t).2
  have k : e.symm.toRingHom (coordinate i)=ds m i i := by
    exact e.symm_apply_eq.mpr (t (.inr (.inr (i,i)))).symm
  have x : e.symm.toRingHom (Polynomial.aeval (coordinate i) p)=
      (p.map (pullback m)).eval (ds m i i) := by
    rw [Polynomial.aeval_def,Polynomial.hom_eval₂,k,Polynomial.eval_map,r]
    rfl
  rw [Identity,← x,map_eq_zero_iff e.symm.toRingHom e.symm.injective,eliminant]
  have := finite_symbolic m
  constructor
  · exact minpoly.dvd _ _
  · rintro ⟨q,rfl⟩
    rw [map_mul,minpoly.aeval,zero_mul]

theorem upper_iff (i : Fin m) (n : ℕ) :
    edDegree m ≤ n ↔ ∃ p : Polynomial (Base m), p≠0 ∧ p.natDegree ≤ n ∧ Identity i p := by
  constructor
  · intro h
    exact ⟨eliminant i,(irreducible i).ne_zero,(eliminant_degree i).le.trans h,
      (identity_iff i _).mpr dvd_rfl⟩
  · rintro ⟨p,t,h,w⟩
    exact (eliminant_degree i).ge.trans ((Polynomial.natDegree_le_of_dvd
      ((identity_iff i _).mp w) t).trans h)

theorem four_single_diagonal : GenericCount 4 31392 ↔
    ∃ p : Polynomial (Base 4), 0 < p.natDegree ∧ p.natDegree=31392 ∧
      DiagonalTest (0 : Fin 4) p := diagonal_test_iff _ _

theorem four_upper : edDegree 4 < 65664 ↔
    ∃ p : Polynomial (Base 4), p≠0 ∧ p.natDegree ≤ 65663 ∧ Identity (0 : Fin 4) p :=
  (Nat.lt_succ_iff (m:=edDegree 4) (n:=65663)).trans (upper_iff _ _)

end SP03.Stein
