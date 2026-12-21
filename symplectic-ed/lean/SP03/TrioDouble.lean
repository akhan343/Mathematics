module
public import SP03.TrioSplit

/-! The two orientations of every pair satisfy the same cell equations in the scalar case. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Gauge.Plane
open Matrix


namespace Trio
open Slice.Four
variable {a b u v s t x y z w : ℂ} {p q : V ℂ}
variable {o : Fin 3 → Bool} {A B : Triple ℂ} {α β γ : ℂ}
variable {d : Idx 3 → ℂ} {r : Idx 3 → V ℂ}

variable {X Y : ComplexMat 3} {P Q E H : Frame 3 ℂ} {K L : Sq 2 ℂ}
variable {l : Fin 2 → ℂ}


variable {V W : Fin 3 → Slice.Four.V ℂ}

def pointU (u s t : ℂ) : Slice.Four.V ℂ := ![u,u,s,t]
def rev (v : Slice.Four.V ℂ) : Slice.Four.V ℂ := ![-v 1,-v 0,-v 3,-v 2]
def first (P Q : Frame 3 ℂ) (i : Fin 3) : Slice.Four.V ℂ :=
  ![P (.inl i) 0,P (.inr i) 1,Q (.inl i) 0,Q (.inr i) 1]
def second (P Q : Frame 3 ℂ) (i : Fin 3) : Slice.Four.V ℂ :=
  ![P (.inl i) 1,-P (.inr i) 0,Q (.inl i) 1,-Q (.inr i) 0]
def eqs (d : Idx 3 → ℂ) (u s t : ℂ) (V : Fin 3 → Slice.Four.V ℂ) :=
  ∀ i, Slice.Four.Cell (top d i) (bot d i) (pointU u s t) (V i)

theorem reverse (h : Slice.Four.Cell b a (pointU u s t) p) :
    Slice.Four.Cell a b (pointU u s t) (rev p) := by
  simp [Slice.Four.Cell,pointU,rev] at h ⊢
  obtain ⟨l,k,j,r⟩ := h
  exact ⟨by linear_combination -k,by linear_combination -l,by linear_combination -r,
    by linear_combination -j⟩

structure Model (d : Idx 3 → ℂ) (X : ComplexMat 3) (P Q : Frame 3 ℂ) (u s t : ℂ) : Prop
    extends Record d X P Q (fun _ => u) where
  force : Forces d P Q s t

theorem model (f : Record d X P Q (fun _ => u)) : ∃ s t, Model d X P Q u s t := by
  obtain ⟨H,v⟩ := f.dual
  obtain ⟨s,t,h⟩ := forces f.crit f.prod f.norm v
  exact ⟨s,t,f,h⟩

theorem Model.rows (h : Model d X P Q u s t) :
    eqs d u s t (first P Q) ∧ eqs d u s t (second P Q) := by
  have a := (normalize_cells h.norm h.gram h.isot h.isoQ h.force).1
  constructor
  · intro i
    have e : first P Q i=dataRows P Q (.inl i) := by
      simp [first,dataRows,(J_apply _ _ _).1]
    rw [e]
    exact a _
  · intro i
    have e : second P Q i=rev (dataRows P Q (.inr i)) := by
      simp [second,dataRows,(J_apply _ _ _).2,rev]
    rw [e]
    exact reverse (a (.inr i))

theorem Model.lines (h : Model d X P Q u s t) :
    Equal.Lines (top d) (bot d) u (s*t) ((u^2-s^2)*(1-t^2)) := by
  intro i
  have k : Slice.Four.F (top d i) (bot d i) (pointU u s t)=0 := by
    by_contra l
    have e := (h.rows.1 i).zero (isUnit_iff_ne_zero.mpr l)
    have f := (h.rows.2 i).zero (isUnit_iff_ne_zero.mpr l)
    obtain ⟨b,j,n⟩ := h.hits i
    have z := And.intro (congrFun e 0) (And.intro (congrFun e 1)
      (And.intro (congrFun f 0) (congrFun f 1)))
    simp [first,second] at z
    apply n
    cases b <;> simp [h.prod,signIndex,Matrix.mul_apply,Fin.sum_univ_two,z]
  simp [Slice.Four.F,pointU] at k
  linear_combination -k

theorem Model.invariant (g : AlgebraicIndependent ℚ d) (h : Model d X P Q u s t)
    {u' s' t' : ℂ} (k : Model d Y E H u' s' t')
    (l : ident (pointU u s t)=ident (pointU u' s' t')) : u=u' ∧ s=s' ∧ t=t' := by
  obtain ⟨i,j,a⟩ := Equal.unique (free_top g) h.lines k.lines
  have q : Slice.Four.invariant (pointU u s t)=Slice.Four.invariant (pointU u' s' t') := by
    rw [← i] at a ⊢
    simp [Slice.Four.invariant,pointU,j,← pow_two,a]
  have v := (Equal.good (free_top g) h.lines).1
  have b := param_unique (p:=pointU u s t) v v q l
  exact ⟨i,congrFun b 2,congrFun b 3⟩

end Trio

end SP03.Series.Gauge.Plane
end

