module
public import SP03.DiagSectorStable

/-! A separator reverses each nonidentity sign on the part supported at singular points. -/
@[expose] public section
noncomputable section
namespace SP03.Triple.FourSplit.Diagonal
open Matrix Matching Census PrimeLift PrimeFiber Module
variable {d : I₄ → ℂ} {n : ℕ}

open MvPolynomial

theorem odd_separator (v : AlgebraicIndependent ℚ d) (f : Finite (Fiber d))
    (g : Masks) (n : g ≠ 0) :
    ∃ q : A d, turnA d g q = -q ∧ ∀ x ∈ residual d, q*x=0 → x=0 := by
  let U := diagonal d
  let u := op d g
  let := Finite.of_equiv _ (rootEquiv d).symm
  let e := Finite.equivFin (Roots U)
  obtain ⟨p,h⟩ := SP03.Odd.Signs.interp (fun i : Roots U => i.val) Subtype.val_injective
    (fun i => ((e i).val : ℂ))
  have a : ∀ Y : Roots U, eval (PrimeFiber.entries Y.val) (p-u.subst p)=0 →
      u.act Y.val=Y.val := by
    intro i y
    rw [map_sub,u.eval_flip,sub_eq_zero,h i] at y
    have w : ((e i).val:ℂ)=(e (u.moved i)).val := y.trans (h (u.moved i))
    exact congrArg Subtype.val (e.injective (Fin.ext (Nat.cast_injective w.symm)))
  have b (i : u.Fix) : Simple U i.val.val :=
    SP03.Odd.Split.regular (fixed_good v g n i).1 (fixed_good v g n i).2
  refine ⟨SP03.Odd.Signs.cls U (p-u.subst p),?_,
    fun x h k => u.isolate b _ a x k (vanishing v g n h)⟩
  change u.flip (SP03.Odd.Signs.cls U _) = _
  rw [SP03.Odd.Signs.flip_cl,map_sub,u.subst2,← neg_sub,map_neg]

def Stable (d : I₄ → ℂ) (space : Submodule ℂ (A d)) : Prop :=
  (space ≤ residual d) ∧
  (∀ q : A d, ∀ {x : A d}, x ∈ space → q*x ∈ space) ∧
  (∀ g : Masks, ∀ {x : A d}, x ∈ space → turnA d g x ∈ space) ∧
  (∀ {x : A d}, x ∈ space → tau d x ∈ space) ∧
  (∀ {x : A d}, x ∈ space → mu d x ∈ space) ∧
  (∀ t : Twist d, ∀ {x : A d}, x ∈ space → t.changeOfSign x ∈ space) ∧
  (∀ t : Quarter.Lift d, ∀ {x : A d}, x ∈ space → t.shift x ∈ space)

/-- An invariant ideal supported on the singular part. -/
def Part (d : I₄ → ℂ) := {S : Submodule ℂ (A d) // Stable d S}

namespace Part
variable (T : Part d)
abbrev space := T.val
theorem below : T.space ≤ residual d := T.property.1
theorem mult : ∀ q : A d, ∀ {x : A d}, x ∈ T.space → q*x ∈ T.space := T.property.2.1
theorem spin : ∀ g : Masks, ∀ {x : A d}, x ∈ T.space → turnA d g x ∈ T.space := T.property.2.2.1
theorem tr : ∀ {x : A d}, x ∈ T.space → tau d x ∈ T.space := T.property.2.2.2.1
theorem mir : ∀ {x : A d}, x ∈ T.space → mu d x ∈ T.space := T.property.2.2.2.2.1
theorem swap : ∀ t : Twist d, ∀ {x : A d}, x ∈ T.space → t.changeOfSign x ∈ T.space := T.property.2.2.2.2.2.1
theorem lift : ∀ t : Quarter.Lift d, ∀ {x : A d}, x ∈ T.space → t.shift x ∈ T.space := T.property.2.2.2.2.2.2
end Part

def supported (d : I₄ → ℂ) : Part d :=
  ⟨residual d,⟨le_rfl,residual_mul,spin_stable,tr_stable,mu_stable,twist_stable,turn_stable⟩⟩

namespace Part
variable (T : Part d)

def mul (q : A d) : End ℂ T.space :=
  (LinearMap.mulLeft ℂ q).restrict (fun _ h => T.mult q h)

def turn (g : Masks) : End ℂ T.space :=
  (turnA d g).toLinearMap.restrict (fun _ h => T.spin g h)

theorem trace_sign (v : AlgebraicIndependent ℚ d) (f : Finite (Fiber d))
    (g : Masks) (n : g ≠ 0) : LinearMap.trace ℂ T.space (turn T g)=0 := by
  let := Series.Gauge.Plane.Pole.finite_length f
  obtain ⟨q,r,z⟩ := odd_separator v f g n
  have j : Function.Injective (mul T q) := by
    rw [injective_iff_map_eq_zero]
    intro x h
    exact Subtype.ext (z x (T.below x.property) (congrArg Subtype.val h))
  let e := LinearEquiv.ofBijective (mul T q) ⟨j,LinearMap.surjective_of_injective j⟩
  have h : e.conj (turn T g) = -turn T g := by
    apply LinearMap.ext
    intro y
    obtain ⟨x,rfl⟩ := e.surjective y
    change e (turn T g (e.symm (e x))) = _
    rw [LinearEquiv.symm_apply_apply]
    apply Subtype.ext
    change q * turnA d g x.val = -(turnA d g (q * x.val))
    rw [map_mul,r]
    exact neg_eq_iff_eq_neg.mp (_root_.neg_mul q (turnA d g x.val)).symm
  have k := LinearMap.trace_conj' (turn T g) e
  rw [h] at k
  exact SP03.Odd.Action.cancel (neg_eq_iff_add_eq_zero.mp
    ((map_neg (LinearMap.trace ℂ T.space) (turn T g)).symm.trans k))

def choice (g : Masks) : End ℂ T.space := chi g • turn T g
def project : End ℂ T.space := ∑ g, choice T g

theorem choice_val (g : Masks) (x : T.space) :
    (choice T g x).val = rep d g x.val := rfl

theorem project_val (x : T.space) : (project T x).val = fourier d x.val := by
  simp [project,fourier,LinearMap.sum_apply,choice_val]

theorem trace_project (v : AlgebraicIndependent ℚ d) (f : Finite (Fiber d)) :
    LinearMap.trace ℂ T.space (project T) = (finrank ℂ T.space : ℂ) := by
  let := Series.Gauge.Plane.Pole.finite_length f
  have z : choice T 0=1 := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    rw [choice_val,rep_zero]
    rfl
  rw [project,map_sum,Finset.sum_eq_single 0,z,LinearMap.trace_one]
  · intro g _ h; rw [choice,map_smul,trace_sign T v f g h,smul_zero]
  simp

end Part

end SP03.Triple.FourSplit.Diagonal
end
