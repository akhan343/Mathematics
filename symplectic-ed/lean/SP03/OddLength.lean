module
public import SP03.OddAction

/-! A length formula on an involution-invariant specialization, with simple fixed points only. -/
@[expose] public section
noncomputable section
namespace SP03.Odd
open Matrix PrimeFiber PrimeLift Module


open MvPolynomial
variable {m : ℕ} {U : ComplexMat m}
namespace Signs
variable (u : Signs U)
abbrev Fix := {Y : Roots U // u.act Y.val=Y.val}

theorem eval_flip (Y : ComplexMat m) (p : PrimeFiber.Pol m ℂ) :
    eval (PrimeFiber.entries Y) (u.subst p) = eval (PrimeFiber.entries (u.act Y)) p := by
  let F (Y : ComplexMat m) : PrimeFiber.Pol m ℂ →ₐ[ℂ] ℂ := aeval (PrimeFiber.entries Y)
  have h : (F Y).comp u.subst=F (u.act Y) := by
    ext i
    simp only [F,subst,AlgHom.comp_apply,aeval_X,PrimeFiber.entries,entry,generic,of_apply,
      map_mul,AlgHom.commutes]
  simpa only [F,AlgHom.comp_apply,aeval_eq_eval] using AlgHom.congr_fun h p

def moved (Y : Roots U) : Roots U := by
  refine ⟨u.act Y.val,?_⟩
  ext i j
  rw [← show eval (PrimeFiber.entries (u.act Y.val)) (equations U (i,j))=_ from
    poly_eq (u.act Y.val) U (i,j),← eval_flip]
  exact mem_zero Y.property (u.equations_subst _)

def ev : AlgebraAt U →ₐ[ℂ] (u.Fix → ℂ) :=
  Ideal.Quotient.liftₐ (ideal U) (AlgHom.pi
    (fun i : u.Fix => aeval (PrimeFiber.entries i.val.val) :
      u.Fix → PrimeFiber.Pol m ℂ →ₐ[ℂ] ℂ)) (fun _ h =>
    funext fun i => mem_zero i.val.property h)

theorem ev_cls (p : PrimeFiber.Pol m ℂ) (i : u.Fix) :
    u.ev (cls U p) i=eval (PrimeFiber.entries i.val.val) p := rfl

def action : Action (AlgebraAt U) u.Fix where
  flip := u.flip
  inv := u.invol
  ev := u.ev
  fixed x := by
    obtain ⟨p,h⟩ := Ideal.Quotient.mk_surjective x
    change cls U p=x at h
    rw [← h,flip_cl]
    ext i
    rw [ev_cls,ev_cls,eval_flip,i.property]

theorem interp {T : Type} [Finite T] (x : T → ComplexMat m) (h : Function.Injective x)
    (w : T → ℂ) : ∃ p, ∀ i, eval (PrimeFiber.entries (x i)) p=w i := by
  let e := Finite.equivFin T
  obtain ⟨p,v⟩ := interpolation (fun i => PrimeFiber.entries (x (e.symm i)))
    (entries_injective.comp (h.comp e.symm.injective)) (w ∘ e.symm)
  exact ⟨p,fun i => by simpa using v (e i)⟩

theorem onto [Finite (Roots U)] : Function.Surjective u.ev := by
  intro w
  obtain ⟨p,t⟩ := interp (fun i : u.Fix => i.val.val)
    (Subtype.val_injective.comp Subtype.val_injective) w
  exact ⟨cls U p,funext fun i => t i⟩

theorem isolate (reg : ∀ i : u.Fix, Simple U i.val.val)
    (q : PrimeFiber.Pol m ℂ) (v : ∀ Y : Roots U, eval (PrimeFiber.entries Y.val) q=0 →
      u.act Y.val=Y.val) : u.action.Separate (cls U q) := by
  intro x t w
  obtain ⟨p,h⟩ := Ideal.Quotient.mk_surjective x
  change cls U p=x at h
  rw [← h] at t w ⊢
  rw [← map_mul] at t
  have c : q*p ∈ ideal U := Ideal.Quotient.eq_zero_iff_mem.mp t
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  by_contra bad
  let I := ideal U
  let J := SP03.multipliers I p
  have proper : J ≠ ⊤ := by
    rw [ne_eq,Ideal.eq_top_iff_one]
    change ¬ (1:PrimeFiber.Pol m ℂ)*p ∈ I
    rwa [one_mul]
  obtain ⟨M,hM,le⟩ := Ideal.exists_le_maximal J proper
  obtain ⟨a,ha⟩ := eq_vanishingIdeal_singleton_of_isMaximal ℂ hM
  have ev (r) (hr : r*p ∈ I) : eval a r = 0 := by
    have g := le (show r ∈ J from hr)
    rwa [ha,mem_vanishingIdeal_singleton_iff,aeval_eq_eval] at g
  let Y : ComplexMat m := of fun i j => a (i,j)
  have r : eqs U Y=0 := by
    ext i j
    rw [show eqs U Y i j = _ from (poly_eq Y U (i,j)).symm]
    exact ev _ (I.mul_mem_right _ (Ideal.subset_span ⟨(i,j),rfl⟩))
  let i : u.Fix := ⟨⟨Y,r⟩,v ⟨Y,r⟩ (ev _ c)⟩
  obtain ⟨z,n,k⟩ := local_ideal (reg i)
  exact n (ev z (k _ (congrFun w i)))

abbrev odd := u.action.anti

theorem length [Finite (Roots U)] [Module.Finite ℂ (AlgebraAt U)]
    (reg : ∀ i : u.Fix, Simple U i.val.val) :
    finrank ℂ (AlgebraAt U)=Nat.card u.Fix+2*finrank ℂ u.odd := by
  let e := Finite.equivFin (Roots U)
  obtain ⟨p,h⟩ := interp (fun i : Roots U => i.val) Subtype.val_injective
    (fun i => ((e i).val : ℂ))
  have a : ∀ Y : Roots U, eval (PrimeFiber.entries Y.val) (p-u.subst p)=0 →
      u.act Y.val=Y.val := by
    intro i v
    rw [map_sub,u.eval_flip,sub_eq_zero,h i] at v
    have w : ((e i).val:ℂ)=(e (u.moved i)).val := v.trans (h (u.moved i))
    exact congrArg Subtype.val (e.injective (Fin.ext (Nat.cast_injective w.symm)))
  apply Action.size (a:=u.action) u.onto _ (u.isolate reg _ a)
  change u.flip (cls U _) = _
  rw [flip_cl,map_sub,u.subst2,← neg_sub,map_neg]

end Signs

end SP03.Odd
