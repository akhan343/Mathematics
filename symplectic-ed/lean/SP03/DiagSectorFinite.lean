module
public import SP03.FourSplitFullCensus

/-! The single joint character controls finiteness of all paired-sign character functions. -/
@[expose] public section
noncomputable section
namespace SP03.Triple.FourSplit.Diagonal
open Matrix Matching Census PrimeLift PrimeFiber Module
variable {d : I₄ → ℂ} {n : ℕ}

theorem finite_by_transport {P Q : Submodule ℂ (A d)} (f : ℂ ≃+* ℂ) (u : A d →+* A d)
    (j : Function.Injective u) (r : ∀ c : ℂ, ∀ x, u (c • x)=f c • u x)
    (s : ∀ x ∈ P, u x ∈ Q) [Module.Finite ℂ Q] : Module.Finite ℂ P := by
  let L : P →ₛₗ[f.toRingHom] Q := {
    toFun := fun x => ⟨_, s x x.property⟩
    map_add' := fun x y => Subtype.ext (map_add _ _ _)
    map_smul' := fun c x => Subtype.ext (r c x) }
  let a : RingHomInvPair f.toRingHom f.symm.toRingHom :=
    ⟨RingHom.ext fun x => f.symm_apply_apply x,RingHom.ext fun x => f.apply_symm_apply x⟩
  let : RingHomInvPair f.symm.toRingHom f.toRingHom := ⟨a.comp_eq₂,a.comp_eq⟩
  exact Module.Finite.of_injective L (fun _ _ h => Subtype.ext (j (congrArg Subtype.val h)))

theorem finite_sector (v : AlgebraicIndependent ℚ d) (f : Module.Finite ℂ (mirrorMinus d)) :
    Module.Finite ℂ (sector d) := by
  obtain ⟨q⟩ := Quarter.lift_exists v
  have a : Module.Finite ℂ (mirrorPlus d) := by
    apply finite_by_transport (Q:=mirrorMinus d) q.f q.shift q.injective q.scalar
    intro x h
    obtain ⟨k,y⟩ := mem_mirrorPlus.mp h
    exact mem_mirrorMinus.mpr ⟨q.keeps k,by rw [q.reverses k,y]⟩
  have b : Module.Finite ℂ (minus d) := by rw [← mirror_sup]; infer_instance
  obtain ⟨t⟩ := twist_exists v
  have j : Function.Injective t.changeOfSign := (show Function.LeftInverse t.rev.changeOfSign
     t.changeOfSign from t.undo).injective
  have c : Module.Finite ℂ (plus d) := by
    apply finite_by_transport (Q:=minus d) t.f t.changeOfSign j t.scalar
    intro x h
    obtain ⟨k,y⟩ := mem_plus.mp h
    exact mem_minus.mpr ⟨t.keeps k,by rw [t.reverses k,y]⟩
  rw [← parity_sup]
  infer_instance

open MvPolynomial
def value (X : Fiber d) : A d →ₐ[ℂ] ℂ :=
  Ideal.Quotient.liftₐ (ideal (diagonal d)) (aeval (PrimeFiber.entries X.val))
    (fun _ h => mem_zero (Asym.zero_iff.mp X.property) h)

theorem value_coord (X : Fiber d) (i j : I₄) : value X (coord d i j)=X.val i j :=
  aeval_X (PrimeFiber.entries X.val) (i,j)

theorem value_turn (X : Fiber d) (g : Masks) (p : PrimeFiber.Pol 4 ℂ) :
    value X (turnA d g (SP03.Odd.Signs.cls (diagonal d) p)) =
      eval (PrimeFiber.entries (spin g X.val)) p :=
  (op d g).eval_flip X.val p

theorem interp_free (x : Fin n → Fiber d)
    (a : Function.Injective fun k : Fin n × Masks => spin k.2 (x k.1).val) :
    Function.Surjective (fun y : sector d => fun i => value (x i) y.val) := by
  classical
  intro w
  obtain ⟨p,h⟩ := SP03.Odd.Signs.interp _ a
    (fun k : Fin n × Masks => if k.2=0 then w k.1 else 0)
  let t := SP03.Odd.Signs.cls (diagonal d) p
  refine ⟨⟨fourier d t,⟨t,rfl⟩⟩,?_⟩
  funext i
  change value (x i) (fourier d t)=w i
  have e (g : Masks) : value (x i) (rep d g t)=if g=0 then w i else 0 := by
    change value (x i) (chi g • turnA d g t)=_
    unfold t; rw [map_smul,value_turn]
    have u := h (i,g)
    change eval (PrimeFiber.entries (spin g (x i).val)) p = if g=0 then w i else 0 at u
    rw [u]
    split
    · subst g; simp [chi,Census.sign]
    simp
  simp [fourier,LinearMap.sum_apply,e]

theorem orbit_bound [Module.Finite ℂ (sector d)] (x : Fin n → Fiber d)
    (a : Function.Injective fun k : Fin n × Masks => spin k.2 (x k.1).val) :
    n ≤ finrank ℂ (sector d) := by
  let L : sector d →ₗ[ℂ] Fin n → ℂ := {
    toFun := fun y i => value (x i) y.val
    map_add' := fun _ _ => funext fun _ => map_add _ _ _
    map_smul' := fun _ _ => funext fun _ => map_smul _ _ _ }
  simpa using LinearMap.finrank_le_finrank_of_surjective (f:=L) (interp_free x a)

end SP03.Triple.FourSplit.Diagonal
end
