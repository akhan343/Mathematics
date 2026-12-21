module
public import SP03.TrioMoment

/-! Three moments and one bit per amplitude determine the entire ordered normalized frame. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Gauge.Plane
open Matrix


namespace Trio
open Slice.Four
variable {a b u v s t x y z w : ℂ} {p q : V ℂ}
variable {o : Fin 3 → Bool} {A B : Triple ℂ} {α β γ : ℂ}
variable {d : Idx 3 → ℂ} {r : Idx 3 → V ℂ}


variable {e : Triple Bool} {r' : Idx 3 → V ℂ}

theorem from_both {S : Type} {f g : Idx 3 → S} (h : ∀ i, f (pick o i)=g (pick o i))
    (u : ∀ i, f (pick o i).swap=g (pick o i).swap) : f=g := by
  funext i
  rcases i with i|i <;> have l := And.intro (h i) (u i) <;>
    cases t : o i <;> simp [pick,signIndex,t] at l <;> tauto

theorem equal_rows (g : AlgebraicIndependent ℚ d) (h : Layout (north d o) (south d o) p e α β)
    (l : Slice.Four.Valid d p r) (l' : Slice.Four.Valid d p r')
    (u : ∀ i, r (pick o i).swap=0) (u' : ∀ i, r' (pick o i).swap=0)
    (c : ∀ i, bit (r (pick o i) 0)=bit (r' (pick o i) 0)) : r=r' := by
  have b := free_orient g o
  have k : Function.Injective (fun i => α-coded (north d o) e i) := by
    have t := free_sign b e
    intro i j s
    exact Sum.inl.inj (t.injective (a₁:=.inl i) (a₂:=.inl j)
      (show coded (north d o) e i=coded (north d o) e j from sub_right_inj.mp s))
  have v := l.2.trans l'.2.symm
  rw [oriented_sum u,oriented_sum u'] at v
  have y (i) := ratio b h i (l.1 (pick o i))
  have y' (i) := ratio b h i (l'.1 (pick o i))
  have s := amplitudes (v:=r ∘ pick o) (w:=r' ∘ pick o) k y y' v
  refine from_both (o:=o) (fun i => ?_) (fun i => (u i).trans (u' i).symm)
  have a : r (pick o i) 0=r' (pick o i) 0 := Slice.Four.decode (s i) (c i)
  have w := h.regular b
  have z := mul_left_cancel₀ (mul_ne_zero w.2.1 w.2.2.1)
    ((y i).trans (by rw [a]; exact (y' i).symm))
  have j := (distinct_data g).1
  have m := mul_left_cancel₀ (j _) ((l.1 (pick o i)).1.symm.trans
    (by rw [a,z]; exact (l'.1 _).1))
  have n := mul_left_cancel₀ (j _) ((l.1 (pick o i)).2.1.symm.trans
    (by rw [a,z]; exact (l'.1 _).2.1))
  funext t
  fin_cases t <;> assumption

abbrev Key := Triple Bool × (Fin 2 → Bool) × Bool × Triple Bool
def Matches (d : Idx 3 → ℂ) (x : Slice.Four.X 3) (k : Key) :=
  ∃ (o e : Triple Bool) (α β : ℂ), e 0=true ∧ Layout (north d o) (south d o) (point x) e α β ∧
    (∀ i, readV x (pick o i).swap=0) ∧
    k=(o,fun i => e i.succ,bit (point x 3),fun i => bit (readV x (pick o i) 0))

theorem key_unique {x y : Slice.Four.X 3} {k : Key} (g : AlgebraicIndependent ℚ d)
    (v : Slice.Four.Valid d (point x) (readV x)) (w : Slice.Four.Valid d (point y) (readV y))
    (i : Matches d x k) (j : Matches d y k) : x=y := by
  obtain ⟨o,e,α,β,i,h,u,rfl⟩ := i
  obtain ⟨o',e',α',β',j,l,z,b⟩ := j
  obtain ⟨rfl,t⟩ := Prod.mk.inj b
  obtain ⟨c,t'⟩ := Prod.mk.inj t
  have eq : e=e' := by
    funext k
    refine Fin.cases (i.trans j.symm) (fun m => congrFun c m) k
  subst e'
  obtain ⟨m,n⟩ := Prod.mk.inj t'
  obtain ⟨a,_,_⟩ := h.unique (free_orient g o) l m
  rw [← a] at w
  exact view_eq a (congrFun (equal_rows g h v w u z (congrFun n)))

end Trio

end SP03.Series.Gauge.Plane
end

