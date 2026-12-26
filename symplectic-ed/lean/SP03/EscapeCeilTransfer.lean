module
public import SP03.EscapeCeilSectors

/-! Exact multiplicities in all eight conic sectors, with an arbitrary
restriction on the rational pole order. -/
@[expose] public section
noncomputable section
namespace SP03.Series.EscapeCeil
open Matrix Gauge.Plane.Pole DiagPhase DiagPhase.FlowPole DiagonalLoss
set_option maxHeartbeats 550000

variable {d : I → ℂ} {V : M} {p : Conic} {U X : HF}

def motion (p : Conic) : HF ≃ HF where
  toFun X := FlowPole.side p.1 (eig p.2.1 (signsF (normalMask p.2.2) X))
  invFun := source (normalMask p.2.2) p.1 p.2.1
  left_inv := by
    intro x
    rcases p with ⟨o,e,t⟩
    cases o <;> cases e <;>
      simp [source,eig,FlowPole.side,signsF_twice,mirror_twice]
  right_inv := by
    intro x
    rcases p with ⟨o,e,t⟩
    cases o <;> cases e <;>
      simp [source,eig,FlowPole.side,signsF_twice,mirror_twice]

theorem motion_critical (p : Conic) :
    critical U X ↔ critical (motion p U) (motion p X) := by
  have a {U X : HF} (o : Bool) (k : critical U X) :
      critical (FlowPole.side o U) (FlowPole.side o X) := by
    cases o
    · exact k
    exact tr_critical k
  have b {U X : HF} (e : Bool) (k : critical U X) :
      critical (eig e U) (eig e X) := by
    cases e
    · exact DiagPole.mirror_critical k
    exact k
  constructor
  · exact fun c => a _ (b _ (signsF_critical _ c))
  intro c
  have r : critical ((motion p).symm (motion p U)) ((motion p).symm (motion p X)) :=
    signsF_critical _ (b _ (a _ c))
  simpa only [Equiv.symm_apply_apply] using r

theorem motion_part (p : Conic) (X : HF) (q : ℚ) :
    part q (motion p X) = change p (part q X) := by
  have l (g : FlowPole.Mask) : part q (signsF g X) = signs g (part q X) := by
    rw [signsF,BoundaryRoute.datum_right,BoundaryRoute.datum_left]; rfl
  rcases p with ⟨o,e,t⟩
  cases o <;> cases e <;>
    simp only [motion,Equiv.coe_fn_mk,FlowPole.side,change,reflect,AlgBridge.turn,eig,
      Bool.false_eq_true,ite_false,ite_true,part_transpose,mirror_part,l]

theorem motion_zero (p : Conic) : change p 0 = 0 := by
  rcases p with ⟨o,e,t⟩
  cases o <;> cases e <;> simp [change,reflect,AlgBridge.turn,signs,Triple.mirror]

def Carry (d : I → ℂ) (p : Conic) (R : ℚ → Prop) (X : HF) :=
  ∃ q : ℚ, R q ∧ q < 0 ∧ low q X ∧ part q X ≠ 0 ∧ Shape d p (part q X)

abbrev Group (d : I → ℂ) (V : M) (p : Conic) (R : ℚ → Prop) :=
  {x : Esc (ray d V) // Carry d p R x.val.val}

theorem transfer {V' : M} (h : FreeRay d V) (h' : FreeRay d V') (p : Conic) :
    ∃ g : Esc (ray d V) ≃ Esc (ray d V'), ∀ x R,
      Carry d base R x.val.val ↔ Carry d p R (g x).val.val := by
  obtain ⟨f,k⟩ := h.matching (h'.acted (normalMask p.2.2) p.1 p.2.1)
  let s : HF ≃ HF := (extend_coeff f.toRingEquiv).mapMatrix.toEquiv.trans (motion p)
  have t : s (ray d V) = ray d V' := by
    have y := FlowPole.map_ray (d:=d) f.toRingEquiv (fun i => on_constants f (.inl i)) V
    rw [k,← source_ray] at y
    exact (congrArg (motion p) y).trans ((motion p).apply_symm_apply (ray d V'))
  have u (X : HF) : critical (ray d V) X ↔ critical (ray d V') (s X) := by
    have v := (Series.transport (extend_coeff f.toRingEquiv) (ray d V) X).trans
      (motion_critical p)
    change critical (ray d V) X ↔ critical (s (ray d V)) (s X) at v
    rwa [t] at v
  have v (X : HF) (q : ℚ) :
      part q (s X) = change p (f.toRingEquiv.mapMatrix (part q X)) := by
    change part q (motion p ((extend_coeff f.toRingEquiv).mapMatrix X)) = _
    rw [motion_part]
    exact congrArg (change p) (Matrix.ext fun i j => coeff_extend _ (X i j) _)
  have n (X : HF) (q : ℚ) : part q (s X) = 0 ↔ part q X = 0 := by
    rw [v,← motion_zero p,(change_inj _).eq_iff,
      map_eq_zero_iff _ f.toRingEquiv.mapMatrix.injective,motion_zero]
  have l (X : HF) (q : ℚ) : low q X ↔ low q (s X) := by
    simp only [low_iff,n]
  let b : DiagonalLoss.Solutions (ray d V) ≃ DiagonalLoss.Solutions (ray d V') :=
    Equiv.subtypeEquiv s u
  let g : Esc (ray d V) ≃ Esc (ray d V') :=
    Equiv.subtypeEquiv b (fun x => not_congr (l x.val 0))
  refine ⟨g,fun x R => ?_⟩
  have y (A : M) : Shape d base (f.toRingEquiv.mapMatrix A) ↔ Shape d base A :=
    ⟨fun h => by
      have t := base_map f.symm h
      have id : f.symm.toRingEquiv.mapMatrix (f.toRingEquiv.mapMatrix A) = A :=
        Matrix.ext fun _ _ => f.symm_apply_apply _
      rwa [id] at t, base_map f⟩
  change _ ↔ Carry d p R (s x.val.val)
  simp only [Carry,← l,ne_eq,n]
  simp only [v,change_shape,y]

theorem between_rays {V' : M} (h : FreeRay d V) (h' : FreeRay d V') (p : Conic)
    (R : ℚ → Prop) : Nat.card (Group d V' p R) = Nat.card (Group d V base R) := by
  obtain ⟨g,v⟩ := transfer h h' p
  exact (Nat.card_congr (Equiv.subtypeEquiv g (fun x => v x R))).symm

theorem same_number (h : FreeRay d V) (p : Conic) (R : ℚ → Prop) :
    Nat.card (Group d V p R) = Nat.card (Group d V base R) := between_rays h h _ _

theorem esc_finite (a : AlgebraicIndependent ℚ d) (h : FreeRay d V) :
    Finite (Esc (ray d V)) := by
  obtain ⟨f⟩ := complex_model
  obtain ⟨b⟩ := independent_equiv
    (independent_input f (mono_low 1 V) (by rw [part_mono]; exact h.joint a))
  let := Finite.of_equiv _ b.symm
  infer_instance

abbrev ConicPart (d : I → ℂ) (V : M) (R : ℚ → Prop) :=
  {x : Esc (ray d V) // ∃ p, Carry d p R x.val.val}

theorem partition (a : AlgebraicIndependent ℚ d) (h : FreeRay d V) (R : ℚ → Prop) :
    Nat.card (ConicPart d V R) = 8 * Nat.card (Group d V base R) := by
  let := esc_finite a h
  let u : (Σ p, Group d V p R) → ConicPart d V R :=
    fun x => ⟨x.2.val,x.1,x.2.property⟩
  have b : Function.Bijective u := by
    constructor
    · rintro ⟨p,⟨x,hx⟩⟩ ⟨p',⟨x',hx'⟩⟩ e
      have ex : x = x' := congrArg Subtype.val e
      subst x'
      obtain ⟨q,_,t,l,n,w⟩ := hx
      obtain ⟨q',_,_,l',n',w'⟩ := hx'
      have y : q=q' := le_antisymm
        (le_of_not_gt fun c => n' (low_iff.mp l _ c))
        (le_of_not_gt fun c => n (low_iff.mp l' _ c))
      subst q'
      have z := distinct_shapes a
        (BoundaryRoute.direction x.val.property (mono_low 1 V) one_pos l t n a) w w'
      subst p'
      rfl
    rintro ⟨x,p,y⟩
    exact ⟨⟨p,x,y⟩,rfl⟩
  rw [← Nat.card_congr (Equiv.ofBijective _ b),Nat.card_sigma]
  simp_rw [same_number h]
  simp [Conic]

#print axioms transfer
#print axioms same_number
#print axioms partition

end SP03.Series.EscapeCeil
end
