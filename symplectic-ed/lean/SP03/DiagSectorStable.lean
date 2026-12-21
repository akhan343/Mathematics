module
public import SP03.DiagSectorKernel

/-! Both semilinear exchanges preserve the kernel of regular evaluation. -/
@[expose] public section
noncomputable section
namespace SP03.Triple.FourSplit.Diagonal
open Matrix Matching Census PrimeLift PrimeFiber Module
variable {d : I₄ → ℂ} {n : ℕ}

theorem twist_stable (t : Twist d) {x : A d} (h : x ∈ residual d) :
    t.changeOfSign x ∈ residual d := by
  apply stable (u:=t.changeOfSign) (f:=t.f.toRingHom) t.on_const _ h
  intro Y
  refine ⟨⟨_,Change.good (g:=oneMask) (f:=t.rev.f) t.rev.on_d Y.property⟩,fun i j => ?_⟩
  change read Y (t.changeOfSign (coord d i j))=t.f (Change.twist oneMask t.f.symm Y.val i j)
  rw [t.on_coord,map_mul,read_const,read_coord,Change.at_entry,map_mul,
      RingEquiv.apply_symm_apply,show t.f (sg oneMask i)=sg oneMask i from
      fixed_sign t.f.toRingHom _ _]

theorem mask : codeMask oneMask=Quarter.b := by
  funext i
  revert i
  decide +kernel

theorem turn_stable (t : Quarter.Lift d) {x : A d} (h : x ∈ residual d) :
    t.shift x ∈ residual d := by
  apply stable (u:=t.shift) (f:=t.f.toRingHom) t.on_const _ h
  intro Y
  have e (i : I₄) : t.rev.f (d i)=d (turnIndex oneMask i) := by
    rw [turnIndex,mask]; exact t.rev.on_d i
  refine ⟨⟨_,Rolls.good (g:=oneMask) (f:=t.rev.f) e Y.property⟩,fun i j => ?_⟩
  change read Y (t.shift (coord d i j))=t.f (Rolls.shift oneMask t.f.symm Y.val i j)
  have k (i : I₄) : t.f (Quarter.a i)=Quarter.a i := by
    have u (v : Fan.Mask 3) (k : Fin 4) : t.f (Fan.signAt v k)=Fan.signAt v k := by
      unfold Fan.signAt; split <;> simp
    cases i <;> simp [Quarter.a,Fan.coeff,u]
  rw [t.on_coord,map_mul,map_mul,read_const,read_const,read_coord,Rolls.entry,map_mul,map_mul,
    RingEquiv.apply_symm_apply]
  simp only [turnSign,turnIndex,mask,← show Quarter.a = Fan.coeff Quarter.b Quarter.u from rfl,
    k,Quarter.p]

theorem fixed_good (v : AlgebraicIndependent ℚ d) (g : Masks) (n : g ≠ 0)
    (X : (op d g).Fix) : Good d X.val.val := by
  apply regular v (rootEquiv d X.val)
  by_contra e
  exact n ((free_iff _).mpr e g X.property)

theorem vanishing (v : AlgebraicIndependent ℚ d) (g : Masks) (n : g ≠ 0)
    {x : A d} (h : x ∈ residual d) : (op d g).ev x=0 := by
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective x
  exact funext fun i => mem.mp h ⟨_,fixed_good v g n i⟩

end SP03.Triple.FourSplit.Diagonal
end
