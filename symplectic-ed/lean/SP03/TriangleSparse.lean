module
public import SP03.TriangleBound

/-! The singleton supports, with a single triangle ratio for each edge. -/
@[expose] public section
noncomputable section
namespace SP03.Triple.Triangle
open Matrix PrimeFiber PrimeLift


variable {T R : Type} [Field R]
def three {A : Type} (a b c : A) (i : E) : A :=
  if i=0 then a else if i=1 then b else c

def six {A : Type} (a b c d e f : A) : I → A := Sum.elim (three a b c) (three d e f)
def nine {A : Type} (a b c d e f g h i : A) : Z E → A :=
  Sum.elim (six a b c d e f) (three g h i)

def sparseChart (a b : C) : Chart E where
  allow e c := decide (c=single a b e)
  col e _ _ := e
  sq e _ := (l e,r e)
  row := nine (.inl 0) (.inl 1)
    (.inr (0,a,0)) (.inr (0,a,1)) (.inr (0,a,2))
    (.inr (1,b,0)) (.inr (1,b,1)) (.inr (1,b,2)) (.inr (2,a+b,0))

def sparseData (d : I → R) (a b : C) : Data R :=
  ⟨d,fun _ _ => 1,fun e c => if c=single a b e then 1 else 0⟩

theorem sparseFit (s : Place) (a b : C) :
    Fits s (sparseData s.d a b) (sparseData sample a b) := by
  refine ⟨rfl,rfl,fun _ _ => At.one _,?_⟩
  intro e c
  simp only [sparseData]
  split; exact At.one _; exact At.zero _

def good (H : Chart T) := ∀ i m, H.row i=.inr m → H.allow m.1 m.2.1=true
theorem sparseGood (a b : C) : good (sparseChart a b) := by
  intro i m k
  rcases i with (i|i)|i <;> fin_cases i <;>
    simp [sparseChart,nine,six,three] at k <;> subst m <;> simp [sparseChart,single]

variable {d : D} {X : ComplexMat 3} {a b : C} {x : Xs ℂ}
theorem allowed_valid (k : AlgebraicIndependent ℚ d) (h : critical (diagonal d) X)
    {H : Chart T} {f : Data ℂ} (g : good H) (w : f.d=d) (t : T → ℂ)
    (v : ∀ e c q, H.allow e c=true →
      line H f (e,c,q) (Sum.elim (diagOf X) t) 1 = 0)
    (j : ∀ e c, squares H f (Sum.elim (diagOf X) t) e c = coord d X e c ^ 2) :
    Valid H f (Sum.elim (diagOf X) t) := by
  constructor
  · intro i
    cases p : H.row i with
    | inl _ => trivial
    | inr m => exact v _ _ _ (g i m p)
  · intro q
    have r := funext fun e => funext fun c => j e c
    rw [quad,r,w]
    exact neutral_eq k h 0 q

def solo (x : Xs ℂ) (a b : C) (e : E) := x e (single a b e)
def ratio (x : Xs ℂ) (a b : C) (e : E) :=
  solo x a b (l e) * solo x a b (r e) / solo x a b e

theorem sparse.nz (t : sparse x a b) (e) : solo x a b e≠0 := (t e _).mpr rfl

theorem sparse.square (t : sparse x a b) (e) :
    ratio x a b (l e) * ratio x a b (r e) = solo x a b e ^ 2 := by
  obtain ⟨p,q,u,v⟩ := cyc e
  unfold ratio
  rw [p,q,u,v]
  have j := t.nz (l e)
  have k := t.nz (r e)
  field_simp

theorem xor_solo (a b : C) (e : E) :
    single a b e + single a b (l e) = single a b (r e) := by revert a b e; decide +kernel

theorem sparse.trim (t : sparse x a b) (e) (i : C) (w : i≠single a b (l e)) :
    prod x e (single a b e) i=0 := by
  have n : x (l e) i=0 := by by_contra u; exact w ((t _ _).mp u)
  rw [prod,n,zero_mul]

theorem sparse_valid (k : AlgebraicIndependent ℚ d) (h : critical (diagonal d) X)
    (t : sparse (coord d X) a b) : Valid (sparseChart a b) (sparseData d a b)
      (Sum.elim (diagOf X) (ratio (coord d X) a b)) := by
  apply allowed_valid k h (sparseGood a b) rfl
  · intro e c q z
    simp only [sparseChart,decide_eq_true_eq] at z
    subst c
    simp only [line,sparseChart,sparseData,Sum.elim_inl,Sum.elim_inr,one_mul,decide_eq_true_eq,
      Finset.sum_ite_eq',Finset.mem_univ,ite_true]
    have g := edge k h e (single a b e) q
    rw [Matrix.mulVec,dotProduct,Finset.sum_eq_single (single a b (l e))] at g
    · rw [prod,xor_solo] at g
      unfold ratio
      apply mul_right_cancel₀ (t.nz e)
      rw [add_mul,zero_mul,mul_assoc _ (_ / _) _,div_mul_cancel₀ _ (t.nz e)]
      exact g
    · intro j _ n; rw [t.trim e j n,mul_zero]
    · simp
  · intro e c
    simp only [squares,sparseChart,sparseData,Sum.elim_inr]
    split
    · subst c; rw [one_mul,t.square]; rfl
    next z =>
      have n : coord d X e c=0 := by by_contra u; exact z ((t _ _).mp u)
      rw [n,zero_mul,zero_pow (by decide)]

end SP03.Triple.Triangle
