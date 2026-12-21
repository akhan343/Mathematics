module
public import SP03.TriangleSupport

/-! The 25 possible supports for the free critical matrices. -/
@[expose] public section
noncomputable section
namespace SP03.Triple.Triangle
open Matrix PrimeFiber PrimeLift


def single (a b : C) : E → C := ![a,b,a+b]
def base (a b : B) : E → B := ![a,b,a+b]
def colors (a b τ : B) (e : E) (h : B) : C := (h,base a b e+h*τ)

def sparse (x : Xs ℂ) (a b : C) := ∀ e c, x e c≠0 ↔ c=single a b e
def double (x : Xs ℂ) (a b τ : B) := ∀ e c, x e c≠0 ↔ c=colors a b τ e c.1

theorem single_law : ∀ a b e, single a b (l e)+single a b (r e)=single a b e := by decide
theorem color_law : ∀ a b τ e i j,
    colors a b τ (l e) i+colors a b τ (r e) j=colors a b τ e (i+j) := by decide +kernel

variable {x : Xs ℂ}
theorem no_repeat (t : thin x) (e h b c) (p : x e (h,b)≠0) (q : x e (h,c)≠0) :
    b=c := by
  rcases t e h with z|z <;> rcases bits b with rfl|rfl <;> rcases bits c with rfl|rfl <;>
    first | rfl | contradiction

def many (x : Xs ℂ) (e : E) := ∃ i j, x e i≠0 ∧ x e j≠0 ∧ i≠j
theorem spread (k : closed x) (v : ∀ e, active x e) {e} (h : many x e) :
    many x (l e) ∧ many x (r e) := by
  obtain ⟨i,j,u,w,z⟩ := h
  obtain ⟨b,m⟩ := v (l e)
  obtain ⟨a,n⟩ := v (r e)
  obtain ⟨s,t,g,o⟩ := cyc e
  have L := k (l e)
  have R := k (r e)
  rw [s,g] at L
  rw [t,o] at R
  exact ⟨⟨a+i,a+j,L _ _ n u,L _ _ n w,fun p => z (add_left_cancel p)⟩,
    ⟨i+b,j+b,R _ _ u m,R _ _ w m,fun p => z (add_right_cancel p)⟩⟩

theorem halves (t : thin x) (k : closed x) (v : ∀ e, active x e)
    (h : ∃ e, many x e) (e : E) (b : B) : ∃ j, x e (b,j)≠0 := by
  obtain ⟨f,w⟩ := h
  have d : many x e := by
    have s : ∀ f e, e=f ∨ e=l f ∨ e=r f := by decide
    rcases s f e with rfl|rfl|rfl
    · exact w
    · exact (spread k v w).1
    · exact (spread k v w).2
  obtain ⟨⟨p,i⟩,⟨q,j⟩,a,c,n⟩ := d
  have y : p≠q := by rintro rfl; exact n (Prod.ext rfl (no_repeat t e p i j a c))
  have w : ∀ p q b : B, p≠q → p=b ∨ q=b := by decide
  rcases w p q b y with rfl|rfl
  · exact ⟨i,a⟩
  · exact ⟨j,c⟩

theorem shape (t : thin x) (k : closed x) (v : ∀ e, active x e) :
    (∃ a b, sparse x a b) ∨ ∃ a b τ, double x a b τ := by
  by_cases h : ∃ e, many x e
  · right
    obtain ⟨a,u⟩ := halves t k v h 0 0
    obtain ⟨b,w⟩ := halves t k v h 1 0
    obtain ⟨c,z⟩ := halves t k v h 0 1
    let τ := a+c
    have f : x 0 (colors a b τ 0 0)≠0 := by simpa [colors,base]
    have g : x 1 (colors a b τ 1 0)≠0 := by simpa [colors,base]
    have p : x 0 (colors a b τ 0 1)≠0 := by
      have n : ∀ a c : B,a+(a+c)=c := by decide
      simpa [colors,base,τ,n]
    have A (e i j) (m : x (l e) (colors a b τ (l e) i)≠0)
        (n : x (r e) (colors a b τ (r e) j)≠0) :
        x e (colors a b τ e (i+j))≠0 := by rw [← color_law]; exact k _ _ _ m n
    have W : ∀ e i, x e (colors a b τ e i)≠0 := by
      intro e i
      fin_cases e <;> rcases bits i with rfl|rfl
      · exact f
      · exact p
      · exact g
      · exact A 1 0 1 (A 2 0 0 f g) p
      · exact A 2 0 0 f g
      · exact A 2 1 0 p g
    refine ⟨a,b,τ,?_⟩
    rintro e ⟨i,j⟩
    exact ⟨fun m => Prod.ext rfl (no_repeat t e i j _ m (W e i)),
      fun m g => W e i ((congrArg (x e) m).symm.trans g)⟩
  left
  obtain ⟨a,u⟩ := v 0
  obtain ⟨b,w⟩ := v 1
  have z : ∀ e, x e (single a b e)≠0 := by
    intro e; fin_cases e
    · exact u
    · exact w
    · exact k 2 a b u w
  refine ⟨a,b,fun e c => ⟨fun p => ?_,fun p => p.symm ▸ z e⟩⟩
  by_contra m
  exact h ⟨e,c,_,p,z e,m⟩

theorem classify (s : Place) {X} (h : critical (diagonal s.d) X) (f : Census.free X) :
    let x := coord s.d X
    full x ∨ (∃ a b, sparse x a b) ∨ ∃ a b τ, double x a b τ := by
  rcases dichotomy s h with u|t
  · exact .inl u
  have k := closure s h t
  exact .inr (shape t k (everywhere s h f k))

end SP03.Triple.Triangle
