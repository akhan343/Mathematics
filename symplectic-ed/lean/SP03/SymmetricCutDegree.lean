module
public import SP03.SymmetricCutInterpolate
public import SP03.GenericRanks

/-! A determinant of order n with filtered linear coefficients has coefficients in degree at most n. -/
@[expose] public section
noncomputable section
namespace SP03.QuadSpan
open Matrix MvPolynomial
set_option maxHeartbeats 1200000
variable {ι R : Type} [CommRing R]
open Window
variable [Algebra ℂ R] (q : S ι ℂ →ₐ[ℂ] R)
def V (n : ℕ) := (words ι ℂ n).map q.toLinearMap

theorem times_one {n : ℕ} (z : R) (a : z ∈ V q 1) (w : R) (b : w ∈ V q n) :
    z*w ∈ V q (n+1) := by
  obtain ⟨u,h,rfl⟩ := a
  obtain ⟨p,k,rfl⟩ := b
  have g : words ι ℂ 1 ≤ (words ι ℂ (n+1)).comap (LinearMap.mulRight ℂ p) := by
    apply grow_le
    · apply Submodule.span_le.mpr
      rintro x (rfl : x=1)
      change 1*p ∈ words ι ℂ (n+1)
      rw [one_mul]; exact increasing _ (Nat.le_succ _) k
    intro i
    have s : words ι ℂ 0 ≤ ((words ι ℂ (n+1)).comap (LinearMap.mulRight ℂ p)).comap
        (LinearMap.mulLeft ℂ (X i)) := by
      apply Submodule.span_le.mpr
      rintro x (rfl : x=1)
      change X i * 1 * p ∈ words ι ℂ (n+1)
      rw [mul_one]; exact times k i
    exact fun _ t => s t
  exact ⟨u*p,g h,map_mul q u p⟩

theorem bounded [Fintype ι] [DecidableEq ι] (M : Matrix ι ι (S ι R))
    (a : ∀ i j, Small (V q 1) (M i j)) :
    Small (V q (Fintype.card ι)) M.det := by
  rw [Matrix.det_apply']
  apply Small.sum
  intro σ _
  have k (s : Finset ι) : Small (V q s.card) (∏ i ∈ s, M (σ i) i) := by
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.prod_empty,Finset.card_empty,← map_one (C : R →+* S ι R)]
      exact Small.constant ⟨1,one_word _,map_one q⟩
    | @insert i s h v =>
      rw [Finset.prod_insert h,Finset.card_insert_of_notMem h]
      exact Small.mul (times_one q) (a _ _) v
  simpa only [map_intCast,Finset.card_univ] using
    (k Finset.univ).factor ((Equiv.Perm.sign σ : ℤ) : S ι ℂ)

variable [Fintype ι]
def coord (i : ι) := q (X i)
def diffs : Submodule ℂ (S ι ℂ) where
  carrier := {p | ∃ r : ι → S ι R, (∀ i, Small (V q 1) (r i)) ∧
    r ⬝ᵥ delta (coord q) = push ι R p - C (q p)}
  zero_mem' := ⟨0,fun _ => Small.zero,by simp⟩
  add_mem' := by
    rintro p t ⟨r,h,s⟩ ⟨v,k,e⟩
    exact ⟨r+v,fun i => (h i).add (k i),by rw [add_dotProduct,s,e,map_add,map_add,map_add]; ring⟩
  smul_mem' := by
    rintro c p ⟨r,h,s⟩
    refine ⟨push ι R (C c) • r,fun i => (h i).factor _,?_⟩
    rw [smul_dotProduct,smul_eq_mul,s,smul_eq_C_mul,map_mul,map_mul,map_mul,
      show q (C c)=algebraMap ℂ R c from q.commutes _,show push ι R (C c) = _ from map_C _ _]
    ring

theorem diffs_two : words ι ℂ 2 ≤ diffs q := by
  classical
  have b : words ι ℂ 0 ≤ diffs q := by
    apply Submodule.span_le.mpr
    rintro p (rfl : p=1)
    exact ⟨0,fun _ => Small.zero,by simp⟩
  have g (p : S ι ℂ) (a : p ∈ words ι ℂ 1) (t : p ∈ diffs q) (i : ι) :
      X i * p ∈ diffs q := by
    obtain ⟨r,k,e⟩ := t
    let w := fun j : ι => if i=j then C (q p) else (0 : S ι R)
    have h (j) : Small (V q 1) (w j) := by
      unfold w
      split
      · exact Small.constant ⟨p,a,rfl⟩
      exact Small.zero
    have v : w ⬝ᵥ delta (coord q) = C (q p) * (X i - C (q (X i))) := by
      simp [w,dotProduct,ite_mul,delta,coord]
    refine ⟨push ι R (X i) • r + w,fun j => ((k j).factor _).add (h j),?_⟩
    rw [add_dotProduct,smul_dotProduct,smul_eq_mul,e,v,map_mul,map_mul,map_mul,
      show push ι R (X i) = _ from map_X _ _]
    ring
  have j : words ι ℂ 1 ≤ diffs q := grow_le b fun i p k =>
    g p (increasing _ (by decide : 0≤1) k) (b k) i
  exact grow_le j fun i p k => g p k (j k) i

end SP03.QuadSpan
end
