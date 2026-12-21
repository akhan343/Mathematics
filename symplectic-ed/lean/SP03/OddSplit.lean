module
public import SP03.TriangleTotal

/-! Splitting a finite algebra by the sign of an involution, allowing nilpotents. -/
@[expose] public section
noncomputable section
namespace SP03.Odd
open Matrix PrimeFiber PrimeLift Module


variable {A Ω : Type} [CommRing A] [Algebra ℂ A]
structure Action (A Ω : Type) [CommRing A] [Algebra ℂ A] where
  flip : A →ₐ[ℂ] A
  inv : ∀ x, flip (flip x)=x
  ev : A →ₐ[ℂ] (Ω → ℂ)
  fixed : ∀ x, ev (flip x)=ev x

namespace Action
variable (a : Action A Ω)
def anti : Submodule ℂ A := (a.flip.toLinearMap + LinearMap.id).ker

theorem mem {x : A} : x ∈ a.anti ↔ a.flip x = -x := by
  rw [anti,LinearMap.mem_ker]
  exact eq_neg_iff_add_eq_zero.symm

theorem minus (x : a.anti) : a.flip x = -(x:A) := a.mem.mp x.property

theorem cancel {V : Type} [AddCommGroup V] [Module ℂ V] {x : V} (e : x+x=0) : x=0 := by
  rw [← two_smul ℂ x] at e
  exact (smul_eq_zero.mp e).resolve_left two_ne_zero

theorem zero (x : a.anti) : a.ev x = 0 := by
  have b := a.fixed x
  rw [a.minus,map_neg] at b
  exact cancel (neg_eq_iff_add_eq_zero.mp b)

def Separate (q : A) := ∀ x, q*x=0 → a.ev x=0 → x=0

def out (q : A) (w : a.flip q = -q) : A →ₗ[ℂ] a.anti × a.anti × (Ω → ℂ) where
  toFun x :=
    (⟨x-a.flip x, a.mem.mpr (by rw [map_sub,a.inv,neg_sub])⟩,
     ⟨q*(x+a.flip x), a.mem.mpr (by rw [map_mul,w,map_add,a.inv,add_comm (a.flip x),neg_mul])⟩,
     a.ev x)
  map_add' x y := by
    ext <;> simp [mul_add] <;> abel
  map_smul' c x := by
    ext <;> simp [smul_sub,← smul_add]

def inside (q : A) : a.anti × a.anti →ₗ[ℂ] a.ev.toLinearMap.ker where
  toFun x := ⟨x.1.val+q*x.2.val,by
    rw [LinearMap.mem_ker,AlgHom.toLinearMap_apply,map_add,map_mul,a.zero,a.zero,mul_zero,add_zero]⟩
  map_add' x y := by ext; simp [mul_add]; abel
  map_smul' c x := by ext; simp [smul_add]

variable {a}
theorem out_inj {q : A} (w : a.flip q= -q) (k : a.Separate q) :
    Function.Injective (a.out q w) := by
  rw [injective_iff_map_eq_zero]
  intro x e
  have b : x-a.flip x=0 := congrArg (fun t => t.1.val) e
  have c : q*(x+a.flip x)=0 := congrArg (fun t => t.2.1.val) e
  have d : a.ev x=0 := congrArg (fun t => t.2.2) e
  rw [← sub_eq_zero.mp b,mul_add] at c
  exact k x (cancel c) d

theorem in_inj {q : A} (w : a.flip q= -q) (k : a.Separate q) :
    Function.Injective (a.inside q) := by
  rw [injective_iff_map_eq_zero]
  rintro ⟨x,y⟩ h
  have e : x.val+q*y.val=0 := congrArg Subtype.val h
  have z := congrArg a.flip e
  rw [map_add,map_mul,w,a.minus,a.minus,neg_mul_neg,map_zero] at z
  have t : q*y.val=0 := by
    have g := congrArg₂ (· + ·) e z
    rw [add_add_add_comm,add_neg_cancel,zero_add,zero_add] at g
    exact cancel g
  rw [t,add_zero] at e
  exact Prod.ext (Subtype.ext e) (Subtype.ext (k _ t (a.zero y)))

theorem size [Finite Ω] [Module.Finite ℂ A] (h : Function.Surjective a.ev)
    {q : A} (w : a.flip q= -q) (k : a.Separate q) :
    finrank ℂ A=Nat.card Ω+2*finrank ℂ a.anti := by
  let := Fintype.ofFinite Ω
  have u := LinearMap.finrank_le_finrank_of_injective (out_inj w k)
  have v := LinearMap.finrank_le_finrank_of_injective (in_inj w k)
  have z := a.ev.toLinearMap.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (show Function.Surjective a.ev.toLinearMap from h),
    finrank_top,Module.finrank_pi] at z
  rw [finrank_prod,finrank_prod,Module.finrank_pi] at u
  rw [finrank_prod] at v
  rw [Nat.card_eq_fintype_card]; omega

end Action

end SP03.Odd
