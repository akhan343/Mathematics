module
public import SP03.TriangleMixed

/-! A one-dimensional bound on the vector of within-edge products. -/
@[expose] public section
noncomputable section
namespace SP03.Triple.Triangle
open Matrix PrimeFiber PrimeLift


variable {α : Type} [Fintype α] [DecidableEq α] {R : Type} [Field R]

def pin (i : α) (M : Matrix α α R) : Matrix α α R :=
  of fun j k => if j=i then (if k=i then 1 else 0) else M j k

theorem pins {s : Place} {M : Matrix α α ℂ} {N : Matrix α α K}
    (a : Match s M N) (i : α) (L : Matrix α α K) (h : L*pin i N=1) :
    ∃ c : α → ℂ, (∀ j, At s (c j) (L j i)) ∧
    ∀ x : α → ℂ, M *ᵥ x=0 → ∀ j, x j=c j*x i := by
  have b : Match s (pin i M) (pin i N) := by
    intro j k
    simp only [pin,of_apply]
    split
    · split; exact At.one _; exact At.zero _
    exact a _ _
  obtain ⟨W,u,v⟩ := b.left L h
  refine ⟨fun j => W j i,fun j => v _ _,fun x e j => ?_⟩
  have z : pin i M *ᵥ x=Pi.single i (x i) := by
    funext k
    by_cases q : k=i
    · subst k; simp [pin,Matrix.mulVec,dotProduct]
    rw [Pi.single_eq_of_ne q]
    simpa only [Matrix.mulVec,dotProduct,pin,of_apply,q,ite_false,Pi.zero_apply]
      using congrFun e k
  have t : W *ᵥ Pi.single i (x i)=x := by rw [← z,mulVec_mulVec,u,one_mulVec]
  exact (by simpa [Matrix.mulVec,dotProduct,Pi.single_apply] using congrFun t.symm j)

abbrev j0 : J := (0,0)
def tab {T : Type} (a b c d e f : T) (j : J) : T :=
  if j.1=0 then (if j.2=0 then a else b)
  else if j.1=1 then (if j.2=0 then c else d)
  else if j.2=0 then e else f

def invPairs : Matrix J J K := of <| tab
  (tab 1 0 0 0 0 0)
  (tab 828 217 615 58 732 964)
  (tab 1000 241 46 362 308 85)
  (tab 262 65 519 487 847 735)
  (tab 238 492 210 857 646 349)
  (tab 994 691 166 338 936 968)

set_option maxHeartbeats 2000000 in
theorem checkPairs : invPairs * pin j0 (pairs sample)=1 := by
  apply Matrix.ext
  simp only [Matrix.mul_apply,Fintype.sum_prod_type,Fin.sum_univ_three,sum_bit,Matrix.one_apply]
  decide +kernel

theorem twins (s : Place) :
    ∃ c : J → ℂ, (∀ j, At s (c j) (invPairs j j0)) ∧ (∀ j, c j ≠ 0) ∧
      ∀ X, critical (diagonal s.d) X → ∀ j, twin (coord s.d X) j = c j*twin (coord s.d X) j0 := by
  obtain ⟨c,w,g⟩ := pins (atPairs s) j0 invPairs checkPairs
  have n : ∀ j, invPairs j j0 ≠ 0 := by decide +kernel
  exact ⟨c,w,fun j => (w j).ne (n j),fun _ h => g _ (pair_eq s.indep h)⟩

def thin (x : Xs ℂ) := ∀ e b, x e (b,0)=0 ∨ x e (b,1)=0
def full (x : Xs ℂ) := ∀ e a, x e a≠0

theorem dichotomy (s : Place) {X} (h : critical (diagonal s.d) X) :
    full (coord s.d X) ∨ thin (coord s.d X) := by
  obtain ⟨c,_,n,g⟩ := twins s
  by_cases v : twin (coord s.d X) j0=0
  · right; intro e b
    apply mul_eq_zero.mp
    change twin (coord s.d X) (e,b) = 0
    rw [g X h,v,mul_zero]
  left
  rintro e ⟨b,t⟩
  have w := mul_ne_zero (n (e,b)) v
  rw [← g X h (e,b),twin,mul_ne_zero_iff] at w
  rcases bits t with rfl|rfl
  · exact w.1
  · exact w.2

end SP03.Triple.Triangle
