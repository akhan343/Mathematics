module
public import SP03.OddTransition

/-! No hidden relations on the representatives under the two-step rank hypothesis. -/
@[expose] public section
noncomputable section
namespace SP03.Odd
open Matrix PrimeFiber PrimeLift Module


open MvPolynomial Window Submodule
namespace Signs
variable {m d h : ℕ} {U : ComplexMat m} (u : Signs U)
theorem generators (i : Entry m) : u.subst (equations U i) ∈ rows (equations U) h := by
  let f := u.subst.toRingHom
  have a : f.mapMatrix (constMat U)=constMat U := Matrix.ext fun j k => u.subst.commutes _
  have b : f.mapMatrix (generic m ℂ)=u.act (generic m ℂ) :=
    Matrix.ext fun j k => aeval_X _ (j,k)
  change f.mapMatrix (eqs (constMat U) (generic m ℂ)) i.1 i.2 ∈ _
  rw [eqs_map,a,b]
  have h : eqs (constMat U) (u.act (generic m ℂ))=u.act (eqs (constMat U) (generic m ℂ)) := by
    simp only [eqs,u.add,u.sub,u.mul,u.tr,form_const,u.constant U u.data]
  rw [h,entry]
  rw [mul_right_comm,← map_mul,← Algebra.smul_def]
  exact Submodule.smul_mem _ (u.s i.1*u.s i.2) (base_row (p:=equations U) i _)

open scoped IsMulCommutative in
theorem representation {B : Type} [AddCommGroup B] [Module ℂ B] (M : (Entry m) → End ℂ B) (c : ∀ i j, Commute (M i) (M j)) :
    ∃ f : P (Entry m) ℂ →ₐ[ℂ] End ℂ B, ∀ i, f (X i)=M i := by
  let S := Algebra.adjoin ℂ (Set.range M)
  have : IsMulCommutative S := Algebra.isMulCommutative_adjoin ℂ (by
    rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ _
    exact c i j)
  let v (i : (Entry m)) : S := ⟨M i,Algebra.subset_adjoin ⟨i,rfl⟩⟩
  refine ⟨S.val.comp (aeval v),fun i => ?_⟩
  rw [AlgHom.comp_apply,aeval_X]
  rfl


variable {u}
namespace Test
variable {B : Spc m} (t : u.Test B d h)

theorem records (f : V m →ₐ[ℂ] Module.End ℂ (Guard.states t.M))
    (hf : ∀ i, f (X i)=t.move i) :
    ∀ n ≤ d+2, ∀ x ∈ words (Entry m) ℂ n, (f x t.start).val=t.raw x := by
  let L : V m →ₗ[ℂ] B × (u.Neg → B) :=
    (Guard.states t.M).subtype.comp ((LinearMap.applyₗ t.start).comp f.toLinearMap)
  let S := (L - t.raw).ker
  have eq (x : V m) : x ∈ S ↔ (f x t.start).val=t.raw x := by
    rw [LinearMap.mem_ker,LinearMap.sub_apply,sub_eq_zero]; rfl
  suffices ∀ n ≤ d+2, words (Entry m) ℂ n ≤ S from fun n p x h => (eq _).mp (this n p h)
  intro n l
  induction n with
  | zero =>
    apply Submodule.span_le.mpr
    rintro x (rfl : x = 1)
    change (1 : V m) ∈ S
    rw [eq,map_one]
    rfl
  | succ n ih =>
    have a := ih (by omega)
    apply grow_le a
    intro i x k
    rw [eq,map_mul,hf,mul_apply_eq_comp]
    exact t.next_state i (increasing _ (show n ≤ d+1 by omega) k) _ ((eq _).mp (a k))

theorem raw_zero (i : Entry m) : t.raw (equations U i)=0 := by
  have w := u.generators (h:=h+1) i
  have a := base_row (p:=equations U) i (h+1)
  rw [raw_eq]
  apply Prod.ext
  · exact t.zero _ (increasing _ (Nat.le_succ _) (Submodule.sub_mem _ a w))
  apply _root_.funext
  intro j
  apply t.zero
  rw [diff,map_mul u.subst,j.property,neg_mul]
  exact Submodule.sub_mem _ (times a _) (Submodule.neg_mem _ (times w _))

include t in
theorem disjoint : Disjoint B (relations (equations U)) := by
  obtain ⟨f,e⟩ := representation (m:=m) (B:=↥(Guard.states t.M)) (fun i => t.move i) t.compatible
  have g := t.records f e (d+2) le_rfl
  have v (i : Entry m) : f (equations U i) t.start = 0 :=
    Subtype.ext ((g _ (Series.Gauge.Plane.Pole.Thin.two_steps _ d i)).trans (t.raw_zero i))
  apply Submodule.disjoint_def.mpr
  intro x b k
  have y : f x t.start=0 := by
    obtain ⟨a,w⟩ := Ideal.mem_span_range_iff_exists_fun.mp k
    rw [← w,map_sum,LinearMap.sum_apply]
    exact Finset.sum_eq_zero fun i _ => by rw [map_mul,mul_apply_eq_comp,v,map_zero]
  have p := g _ (increasing _ (show d ≤ d+2 by omega) (t.small b).1)
  rw [y] at p
  have z : t.proj (u.delta x)=0 := congrArg Prod.fst p.symm
  rw [u.diff,(u.negative _).mp (t.small b).2,sub_neg_eq_add,map_add] at z
  exact congrArg Subtype.val ((t.ident ⟨x,b⟩).symm.trans (Action.cancel z))

end Test

end Signs

end SP03.Odd
