module
public import FR11.ObstructionNet

/-!
# Coloring complementary splits by an odd test
-/

@[expose] public section
noncomputable section
namespace FR11.Products

open Finset Polynomial
open FR11.Sextic (Fac key)
variable {n : ℕ}

/-- Coefficientwise continuity on polynomials of degree at most n. -/
def PolyFamily (n : ℕ) {T : Type} [TopologicalSpace T] (f : T → ℂ[X]) : Prop :=
  (∀ x, (f x).natDegree ≤ n) ∧ ∀ i, Continuous (fun x => (f x).coeff i)

/-- The value is insensitive to shifting a complex factor from one argument to
the other. This permits a continuous sign on unordered splits. -/
structure SplitTest (n : ℕ) where
  val : ℂ[X] → ℂ[X] → ℝ
  symm : ∀ f g, val f g = val g f
  move : ∀ c f g, val (C c * f) g = val f (C c * g)
  odd : ∀ f g, val (-f) g = -val f g
  cont : ∀ {T : Type} [TopologicalSpace T] {f g : T → ℂ[X]},
    PolyFamily n f → PolyFamily n g → Continuous (fun x => val (f x) (g x))



namespace Net
variable (N : Net n) (B : SplitTest n)

def left (d : N.Fact) (s : (Block n)) := C (N.scale d) * facProd (N.factors d) s
def right (d : N.Fact) (s : (Block n)) := facProd (N.factors d) sᶜ

theorem left_right (d : N.Fact) (s : (Block n)) :
    N.left d s * N.right d s = N.p (N.signal d).val := by
  rw [left, right, mul_assoc, facProd_split, ← N.equation]

theorem left_ne (d : N.Fact) (s : (Block n)) : N.left d s ≠ 0 :=
  mul_ne_zero (C_ne_zero.mpr (N.scale_ne d)) (facProd_ne _ _)

theorem right_ne (d : N.Fact) (s : (Block n)) : N.right d s ≠ 0 := facProd_ne _ _

theorem left_family {s : (Block n)} (hs : s ∈ halves n) :
    PolyFamily n (fun d => N.left d s) := by
  refine ⟨fun d => (natDegree_C_mul_le _ _).trans
    ((facProd_deg _ _).trans (mem_halves.mp hs).le), ?_⟩
  intro i
  simp only [left, coeff_C_mul]
  exact N.scale_cont.mul ((continuous_facProd s i).comp N.factors_cont)

theorem right_family {s : (Block n)} (hs : s ∈ halves n) :
    PolyFamily n (fun d => N.right d s) := by
  refine ⟨fun d => (facProd_deg _ _).trans (mem_halves.mp (compl_mem hs)).le, ?_⟩
  intro i
  exact (continuous_facProd sᶜ i).comp N.factors_cont

def ink (d : N.Fact) : (Color n) :=
  fun s => (SignType.sign (B.val (N.left d s) (N.right d s)) : ℤ)

theorem ink_compl (d : N.Fact) (s : (Block n)) : N.ink B d sᶜ = N.ink B d s := by
  unfold ink left right
  rw [compl_compl, B.move, B.symm]

theorem ink_relabel {d d' : N.Fact} (h : N.signal d = N.signal d')
    {e : Equiv.Perm (Label n)} (he : ∀ i, key (N.factors d i) = key (N.factors d' (e i)))
    (s : (Block n)) : N.ink B d s = N.ink B d' (s.map e.toEmbedding) := by
  obtain ⟨a,ha⟩ := match_proportional he sᶜ
  have em : sᶜ.map e.toEmbedding = (s.map e.toEmbedding)ᶜ := by
    ext
    simp [mem_map_equiv]
  rw [em] at ha
  have hr : N.right d s = C a * N.right d' (s.map e.toEmbedding) := ha
  have hl : C a * N.left d s = N.left d' (s.map e.toEmbedding) := by
    apply mul_right_cancel₀ (N.right_ne d' (s.map e.toEmbedding))
    rw [mul_comm (C a), mul_assoc, ← hr, N.left_right, N.left_right, h]
  unfold ink
  rw [hr, ← B.move, hl]

theorem ink_neg {d d' : N.Fact} (hy : N.factors d' = N.factors d)
    (hc : N.scale d' = -N.scale d) : N.ink B d' = -N.ink B d := by
  funext s
  simp only [ink, left, right, hy, hc, map_neg, neg_mul, B.odd, Left.sign_neg,
    SignType.coe_neg, Pi.neg_apply]

theorem ink_sq {d : N.Fact} {s : (Block n)}
    (hv : B.val (N.left d s) (N.right d s) ≠ 0) : N.ink B d s ^ 2 = 1 := by
  rcases lt_or_gt_of_ne hv with h | h
  · simp [ink, sign_neg h]
  · simp [ink, sign_pos h]

theorem ink_cont {s : (Block n)} (hs : s ∈ halves n)
    (hv : ∀ d, B.val (N.left d s) (N.right d s) ≠ 0) :
    Continuous (fun d => N.ink B d s) := by
  have hc := B.cont (N.left_family hs) (N.right_family hs)
  have h : Continuous fun d => SignType.sign (B.val (N.left d s) (N.right d s)) :=
    continuous_iff_continuousAt.mpr (fun d =>
      (continuousAt_sign_of_ne_zero (hv d)).comp (f := fun x => B.val (N.left x s) (N.right x s)) hc.continuousAt)
  exact (show Continuous (fun x : SignType => (x : ℤ)) from continuous_of_discreteTopology).comp h

theorem perm {d d' : N.Fact} (h : N.signal d = N.signal d') :
    ∃ e : Equiv.Perm (Label n), ∀ i, key (N.factors d i) = key (N.factors d' (e i)) := by
  apply match_roots (N.scale_ne d) (N.scale_ne d')
  rw [← N.equation, ← N.equation, h]


def color (d : N.Fact) (s : Block n) : ℤ :=
  if s ∈ halves n then N.ink B d s else 0

theorem color_cont (hv : ∀ d s, s ∈ halves n → B.val (N.left d s) (N.right d s) ≠ 0) :
    Continuous (N.color B) := by
  apply continuous_pi
  intro s
  by_cases hs : s ∈ halves n
  · simp only [color, ite_eq_left hs]
    exact N.ink_cont B hs fun d => hv d s hs
  · simp only [color, ite_eq_right hs]
    exact continuous_const

theorem color_relabel {d d' : N.Fact} (h : N.signal d = N.signal d')
    {e : Equiv.Perm (Label n)} (he : ∀ i, key (N.factors d i) = key (N.factors d' (e i)))
    (s : Block n) : N.color B d s = N.color B d' (s.map e.toEmbedding) := by
  simp only [color, mem_halves, card_map, N.ink_relabel B h he s]

theorem color_neg {d d' : N.Fact} (hy : N.factors d' = N.factors d)
    (hc : N.scale d' = -N.scale d) : N.color B d' = -N.color B d := by
  funext s
  by_cases h : s ∈ halves n <;> simp [color, h, N.ink_neg B hy hc]

theorem color_compl (d : N.Fact) {s : Block n} (hs : s ∈ halves n) :
    N.color B d sᶜ = N.color B d s := by
  simp only [color, ite_eq_left (compl_mem hs), ite_eq_left hs, N.ink_compl]

end Net
end FR11.Products
