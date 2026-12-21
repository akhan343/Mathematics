module
public import SP03.TrioCode

/-! At most 64 full-support central matrices can have distinct nonzero Gram eigenvalues. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Gauge.Plane
open Matrix


namespace Trio
open Slice.Four
variable {a b u v s t x y z w : ℂ} {p q : V ℂ}
variable {o : Fin 3 → Bool} {A B : Triple ℂ} {α β γ : ℂ}
variable {d : Idx 3 → ℂ} {r : Idx 3 → V ℂ}


open Slice
variable {x : Slice.Four.X 3}

def HasCells (r : Idx 3 → V ℂ) := ∀ i, ∃ j, r (signIndex i j)≠0

theorem full_cells (b : ∀ i, Hits (matrix x) i) : HasCells (readV x) := by
  intro i
  obtain ⟨e,j,n⟩ := b i
  rcases Four.paired n with t|t
  · exact ⟨e,t⟩
  exact ⟨!e,by cases e <;> exact t⟩

theorem list_exists (g : AlgebraicIndependent ℚ d) (h : Slice.Four.Valid d p r)
    (n : p 0≠p 1) (k : HasCells r) :
    ∃ (o e : Triple Bool) (α β : ℂ), e 0=true ∧
      Layout (north d o) (south d o) p e α β ∧ ∀ i, r (pick o i).swap=0 := by
  choose o a using k
  have f (i) : Slice.Four.F (north d o i) (south d o i) p=0 := by
    by_contra t
    exact a i ((h.1 (pick o i)).zero (isUnit_iff_ne_zero.mpr t))
  obtain ⟨e,α,β,y,b⟩ := arrange (on_three g h n) f
  exact ⟨o,e,α,β,y,b,fun i => disjoint g h n _ (a i)⟩

theorem regular (g : AlgebraicIndependent ℚ d) (h : Slice.Four.Valid d p r)
    (n : p 0≠p 1) (k : HasCells r) : p 0≠0 ∧ p 1≠0 := by
  obtain ⟨o,e,α,β,_,l,_⟩ := list_exists g h n k
  obtain ⟨a,b,_⟩ := l.regular (free_orient g o)
  rw [l.1.1,l.1.2.1]
  exact ⟨pow_ne_zero _ a,pow_ne_zero _ b⟩

theorem key_exists (g : AlgebraicIndependent ℚ d) (h : Good (diagonal d) x)
    (b : ∀ i, Hits (matrix x) i) : ∃ k, Matches d x k := by
  have v := h.zero
  rw [rows_apply,stdJ,← valid_iff] at v
  have n : point x 0≠point x 1 := h.normal.sep.ne (show (0:Fin 2)≠1 by decide)
  obtain ⟨o,e,α,β,y,l,w⟩ := list_exists g v n (full_cells b)
  exact ⟨_,o,e,α,β,y,l,w,rfl⟩

def Simple (d : Idx 3 → ℂ) := {z : FullSupport d // Four.Admissible z.val.val}

theorem simple_upper (g : AlgebraicIndependent ℚ d) : Nat.card (Simple d)≤64 := by
  choose A B c s using fun z : Simple d => z.property
  let f (z : Simple d × Label 2) :=
    encoded (diagonal d) z.1.val.val.val (A z.1*Slice.signed z.2) (B z.1*Slice.signed z.2)
      (c z.1 ∘ z.2.1)
  have app (z : Simple d × Label 2) : matrix (f z)=z.1.val.val.val :=
    ((s z.1).change z.2).matrix _
  have h (z) : Good (diagonal d) (f z) := ((s z.1).change z.2).good z.1.val.val.property.1
  have v (z) : Slice.Four.Valid d (point (f z)) (readV (f z)) := by
    have t := (h z).zero
    rwa [rows_apply,stdJ,← valid_iff] at t
  choose K t using fun z => key_exists g (h z) (by rw [app];exact z.1.val.property)
  have j : Function.Injective K := by
    rintro ⟨z,a⟩ ⟨w,b⟩ e
    have k := key_unique g (v (z,a)) (v (w,b)) (t _) (e.symm ▸ t (w,b))
    have p : z=w := Subtype.ext (Subtype.ext (Subtype.ext ((app (z,a)).symm.trans
      ((congrArg matrix k).trans (app (w,b))))))
    subst w
    have m : A z*Slice.signed a=A z*Slice.signed b := congrArg (fun y => fstM (vec y)) k
    have l := congrArg (fun M : Thin 3 2 => (A z)ᵀ*M) m
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,(s z).norm,Matrix.one_mul,Matrix.one_mul] at l
    rw [Slice.signed_inj l]
  have b := Nat.card_le_card_of_injective K j
  rw [Nat.card_prod,Nat.card_eq_fintype_card (α:=Label 2),Slice.label_card,
    Nat.card_eq_fintype_card (α:=Key)] at b
  norm_num [Key,Triple,Fintype.card_fun,Nat.factorial] at b
  omega

end Trio

end SP03.Series.Gauge.Plane
end

