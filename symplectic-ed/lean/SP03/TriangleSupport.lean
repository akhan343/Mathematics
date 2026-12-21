module
public import SP03.TrianglePin

/-! Closure and nonemptiness on the locus with trivial paired-sign stabilizer. -/
@[expose] public section
noncomputable section
namespace SP03.Triple.Triangle
open Matrix PrimeFiber PrimeLift


def active (x : Xs ℂ) (e : E) := ∃ a, x e a≠0
def closed (x : Xs ℂ) := ∀ e b c, x (l e) b≠0 → x (r e) c≠0 → x e (b+c)≠0
theorem xor (a b : C) : (a+b)+b=a ∧ (a+b)+a=b := by revert a b; decide

theorem closure (s : Place) {X} (h : critical (diagonal s.d) X)
    (t : thin (coord s.d X)) : closed (coord s.d X) := by
  intro e b c u v w
  have z : coupling s.d e (b+c) *ᵥ prod (coord s.d X) e (b+c) = 0 := by
    funext i
    simpa only [w,mul_zero,zero_add,Pi.zero_apply] using edge s.indep h e (b+c) i
  have m : ∃ a, coord s.d X (l e) a=0 := by
    rcases t (l e) 0 with n | n <;> exact ⟨_,n⟩
  obtain ⟨a,j⟩ := m
  have p := congrFun (missing s z a (by rw [prod,j,zero_mul])) b
  rw [prod,(xor b c).2,Pi.zero_apply] at p
  exact mul_ne_zero u v p

def invol (e : E) : Census.G := if e=0 then Census.w else if e=1 then Census.u else Census.v
theorem invol_ne : ∀ e, invol e≠0 := by decide
theorem invol_eq (e : E) (i : E) (b : B) :
    Census.signs (invol e) (ix i b) = Census.sign (Census.bitAt (invol e) (ix i 0)) := by
  rcases bits b with rfl|rfl <;> rfl

theorem supported (s : Place) {X} (h : critical (diagonal s.d) X)
    (f : Census.free X) (e : E) : active (coord s.d X) (l e) ∨ active (coord s.d X) (r e) := by
  by_contra! t
  have n (i) (v : i ≠ e) (b) : coord s.d X i b=0 := by
    by_contra z
    have a : ∀ e i : E, i≠e → i=l e ∨ i=r e := by decide
    rcases a e i v with rfl|rfl
    · exact t.1 ⟨b,z⟩
    · exact t.2 ⟨b,z⟩
  have eq : ∀ e, Census.bitAt (invol e) (ix (l e) 0) = Census.bitAt (invol e) (ix (r e) 0) := by
    decide +kernel
  have u (a b : B) (y : ℂ) (z : a=b ∨ y=0) : Census.sign a*y*Census.sign b=y := by
    rcases z with rfl|rfl
    · rw [mul_right_comm,Census.sign_square,one_mul]
    · simp
  apply invol_ne e
  apply f
  apply Matrix.ext
  apply of_bands
  · intro i a b
    rw [Census.turn_apply,invol_eq,invol_eq]; exact u _ _ _ (.inl rfl)
  · intro i a b
    rw [Census.turn_apply,invol_eq,invol_eq]
    apply u
    by_cases m : i=e
    · exact .inl (m.symm ▸ eq e)
    · right; change tr X 0 _ _=0; rw [upper s.indep h]; simp [band,n i m]
  · intro i a b
    rw [Census.turn_apply,invol_eq,invol_eq]
    apply u
    by_cases m : i=e
    · subst i; exact .inl (eq e).symm
    · right; change tr X 0 _ _=0; rw [lower s.indep h]; simp [band,n i m]

theorem everywhere (s : Place) {X} (h : critical (diagonal s.d) X) (f : Census.free X)
    (c : closed (coord s.d X)) (e : E) : active (coord s.d X) e := by
  by_contra v
  have w := supported s h f (l e)
  have z := supported s h f (r e)
  obtain ⟨p,q,r',t⟩ := cyc e
  rw [p,r',or_iff_left v] at w
  rw [q,t,or_iff_right v] at z
  obtain ⟨a,b⟩ := z
  obtain ⟨i,j⟩ := w
  exact v ⟨_,c e a i b j⟩

end SP03.Triple.Triangle
