module
public import SP03.SteinCertificate

/-! Graph coordinates identify the generic quotient with a purely transcendental field over ℚ. -/
@[expose] public section
noncomputable section
namespace SP03.Stein
open Matrix
variable {m : ℕ}

open MvPolynomial

theorem free_generators (m : ℕ) :
    Function.Injective (eval₂Hom (rat m) (generators m) : Parameters m →+* RingOf m) := by
  obtain ⟨b,c,d,a⟩ := independent_blocks m
  obtain ⟨e⟩ := zeros_count a
  let w := e.symm ⟨0,(degree_bounds m).1⟩
  obtain ⟨f,_,u,v⟩ := symbolic_embedding a w.val w.property
  have t : f ∘ generators m=entries b c (read w.val) := by
    funext i
    rcases i with i|i|i
    · exact v (.inl i)
    · exact v (.inr (.inl i))
    · exact congrFun u (some i)
  have k (p : Parameters m) :
      f (eval₂Hom (rat m) (generators m) p)=aeval (entries b c (read w.val)) p := by
    rw [← t]
    induction p using MvPolynomial.induction_on with
    | C r =>
      rw [eval₂Hom_C,aeval_C]
      exact DFunLike.congr_fun (Subsingleton.elim (f.comp (rat m)) (algebraMap ℚ ℂ)) r
    | add p q l r => rw [map_add,map_add,l,r,map_add]
    | mul_X p i k => rw [map_mul,map_mul,k,eval₂Hom_X',map_mul,aeval_X]; rfl
  have h := (vanishing.mp w.property).1
  intro p q l
  apply graph_independent a h.1 h.2
  rw [← k,← k,l]

theorem rational (m : ℕ) : ∃ e : Base m ≃+* RingOf m,
    ∀ i, e (variableAt m i)=generators m i := by
  let := (field m).toField
  let j : Base m →+* RingOf m := IsFractionRing.lift (free_generators m)
  have k (p : Parameters m) : j (algebraMap (Parameters m) (Base m) p)=
      eval₂Hom (rat m) (generators m) p := IsFractionRing.lift_algebraMap _ _
  have s : Function.Surjective j := by
    intro x
    obtain ⟨p,q,u,h⟩ := generation x
    let r := algebraMap (Parameters m) (Base m)
    refine ⟨r p / r q,?_⟩
    rw [map_div₀,show j (r p)=_ from k p,show j (r q)=_ from k q,← h,mul_comm,
      mul_div_cancel_right₀ _ u.ne_zero]
  refine ⟨RingEquiv.ofBijective j ⟨j.injective,s⟩,fun i => ?_⟩
  exact (k (X i)).trans (eval₂Hom_X' _ _ _)

theorem relation (m : ℕ) :
    evaluate ((bs m).map (coeff m)) ((cs m).map (coeff m)) ((ds m).map (coeff m))
      (components m)=0 := by
  rw [← specialize (coeff m) (bs m) (cs m) (ds m) (components m) (π m)
    (fun _ => rfl) (fun _ => rfl)]
  exact funext fun i => Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨i,rfl⟩)

def image (m : ℕ) : Block m (Base m) :=
  ((den (ds m))^2)⁻¹ • num (bs m) (cs m) (ds m)

theorem graph_action (e : Base m ≃+* RingOf m)
    (t : ∀ i, e (variableAt m i)=generators m i) :
    den (ds m) ≠ 0 ∧ ∀ i, e.symm (coeff m (variableAt m i))=graph (bs m) (cs m) (image m) i := by
  let f := e.symm.toRingHom
  have q : f ∘ generators m=variableAt m := funext fun i => by
    change e.symm (generators m i)=_
    rw [← t,e.symm_apply_apply]
  have h : ((bs m).map (coeff m)).map f=bs m := Matrix.ext fun i j => congrFun q (.inl (i,j))
  have k : ((cs m).map (coeff m)).map f=cs m := Matrix.ext fun i j => congrFun q (.inr (.inl (i,j)))
  have u : read (f ∘ components m)=ds m := Matrix.ext fun i j => congrFun q (.inr (.inr (i,j)))
  have z := map_evaluate f ((bs m).map (coeff m)) ((cs m).map (coeff m)) ((ds m).map (coeff m))
      (components m)
  rw [relation,h,k,show f ∘ (0 : Slot m → RingOf m)=0 from funext fun _ => map_zero f,
    evaluate,u] at z
  have v : f (components m none)*den (ds m)=1 := sub_eq_zero.mp (congrFun z.symm none)
  have n : den (ds m)≠0 := right_ne_zero_of_mul (v ▸ one_ne_zero)
  refine ⟨n,?_⟩
  rintro (i|i|⟨i,j⟩)
  · exact congrFun q (.inl i)
  · exact congrFun q (.inr (.inl i))
  have y : num (bs m) (cs m) (ds m) i j =
      den (ds m)^2*f (coeff m (ds m i j)) := sub_eq_zero.mp (congrFun z.symm (some (i,j)))
  change f (coeff m (ds m i j))= (den (ds m)^2)⁻¹ * num (bs m) (cs m) (ds m) i j
  rw [y,inv_mul_cancel_left₀ (pow_ne_zero 2 n)]
end SP03.Stein
