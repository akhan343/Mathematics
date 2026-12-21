module
public import SP03.Transvections
public import SP03.Univariate

/-! Every two complex points in the critical incidence correspondence lie
on a single polynomial path. The data along it are allowed to move. -/
@[expose] public section
noncomputable section
namespace SP03
open Matrix

def PolyFn (f : ℂ → ℂ) : Prop := ∃ p : Polynomial ℂ, ∀ t, p.eval t = f t

namespace PolyFn
variable {f g : ℂ → ℂ}
theorem const (c : ℂ) : PolyFn fun _ => c := ⟨.C c, fun _ => Polynomial.eval_C⟩
theorem var : PolyFn fun t => t := ⟨.X, fun _ => Polynomial.eval_X⟩
theorem add (hf : PolyFn f) (hg : PolyFn g) : PolyFn fun t => f t + g t := by
  obtain ⟨p,hp⟩ := hf
  obtain ⟨q,hq⟩ := hg
  exact ⟨p+q, fun t => by rw [Polynomial.eval_add,hp,hq]⟩
theorem sub (hf : PolyFn f) (hg : PolyFn g) : PolyFn fun t => f t - g t := by
  obtain ⟨p,hp⟩ := hf
  obtain ⟨q,hq⟩ := hg
  exact ⟨p-q, fun t => by rw [Polynomial.eval_sub,hp,hq]⟩
theorem mul (hf : PolyFn f) (hg : PolyFn g) : PolyFn fun t => f t * g t := by
  obtain ⟨p,hp⟩ := hf
  obtain ⟨q,hq⟩ := hg
  exact ⟨p*q, fun t => by rw [Polynomial.eval_mul,hp,hq]⟩
theorem sum {ι : Type} [Fintype ι] {a : ℂ → ι → ℂ} (h : ∀ i, PolyFn fun t => a t i) :
    PolyFn fun t => ∑ i, a t i := by
  choose p hp using h
  exact ⟨∑ i, p i, fun t => by simp [Polynomial.eval_finsetSum,hp]⟩

theorem finite_zero (hf : PolyFn f) {t₀ : ℂ} (ne : f t₀ ≠ 0) :
    {t | f t = 0}.Finite := by
  obtain ⟨p,hp⟩ := hf
  have pn : p ≠ 0 := fun h => ne (by simp [← hp, h])
  exact (Polynomial.finite_setOfPred_isRoot pn).subset fun t ht => (hp t).trans ht
end PolyFn

variable {m : ℕ}

def PolyMat (A : ℂ → ComplexMat m) := ∀ i j, PolyFn fun t => A t i j

namespace PolyMat
variable {A B : ℂ → ComplexMat m}
theorem const (M : ComplexMat m) : PolyMat fun _ => M := fun _ _ => .const _
theorem add (a : PolyMat A) (b : PolyMat B) : PolyMat fun t => A t + B t :=
  fun i j => (a i j).add (b i j)
theorem sub (a : PolyMat A) (b : PolyMat B) : PolyMat fun t => A t - B t :=
  fun i j => (a i j).sub (b i j)
theorem smul {f : ℂ → ℂ} (h : PolyFn f) (a : PolyMat A) : PolyMat fun t => f t • A t :=
  fun i j => h.mul (a i j)
theorem mul (a : PolyMat A) (b : PolyMat B) : PolyMat fun t => A t * B t := by
  intro i j
  simp only [Matrix.mul_apply]
  exact PolyFn.sum fun k => (a i k).mul (b k j)
theorem transvection (a : PolyMat A) (w : Vec m) (c : ℂ) :
    PolyMat fun t => slide (A t) w (t*c) := by
  intro i j
  have hp : PolyFn fun t => form w ((A t).col j) := by
    simp only [form,dotProduct,mulVec,col_apply]
    exact PolyFn.sum fun k => (PolyFn.const _).mul
      (PolyFn.sum fun l => (PolyFn.const _).mul (a l j))
  exact (a i j).add (((PolyFn.var.mul (.const c)).mul hp).mul (.const (w i)))
theorem objective (a : PolyMat A) (b : PolyMat B) :
    PolyFn fun t => value (A t) (B t) := by
  have tr : PolyMat fun t => (B t - A t)ᵀ := fun i j => (b.sub a) j i
  exact PolyFn.sum fun i => (tr.mul (b.sub a)) i i
end PolyMat

theorem sp_path {X Y : ComplexMat m} (a : Sp X) (b : Sp Y) :
    ∃ Z : ℂ → ComplexMat m, PolyMat Z ∧ Z 0 = X ∧ Z 1 = Y ∧ ∀ t, Sp (Z t) := by
  let P := fun M => ∃ Z : ℂ → ComplexMat m, PolyMat Z ∧ Z 0 = X ∧ Z 1 = M ∧ ∀ t, Sp (Z t)
  refine transvection_induction P ?_ a b ⟨fun _ => X, .const _, rfl, rfl, fun _ => a⟩
  rintro M _ ⟨Z,h,z,o,s⟩ w c
  exact ⟨_,h.transvection w c,by simp [z],by simp [o],fun t => slide_sp (s t) _ _⟩

theorem incidence_path {U X V Y : ComplexMat m} (cx : critical U X) (cy : critical V Y) :
    ∃ W Z : ℂ → ComplexMat m, PolyMat W ∧ PolyMat Z ∧
      W 0 = U ∧ W 1 = V ∧ Z 0 = X ∧ Z 1 = Y ∧ ∀ t, critical (W t) (Z t) := by
  obtain ⟨a,K,⟨k,e⟩,_⟩ := normal_iff.mp cx
  obtain ⟨b,L,⟨l,d⟩,_⟩ := normal_iff.mp cy
  obtain ⟨Z,h,z,o,s⟩ := sp_path a b
  let R := fun t : ℂ => (1-t) • K + t • L
  have r : PolyMat R :=
    (PolyMat.smul ((PolyFn.const 1).sub .var) (.const K)).add (PolyMat.smul .var (.const L))
  have sk (t : ℂ) : skew (R t) := by
    simp [skew,R,show Kᵀ = -K from k,show Lᵀ = -L from l,add_comm]
  refine ⟨_,Z,h.add (((PolyMat.const (std m ℂ)).mul h).mul r),h,?_,?_,z,o,
    fun t => from_normal (s t) (sk t) rfl⟩
  · simp [R,z,e]
  · simp [R,o,d]

end SP03
end
