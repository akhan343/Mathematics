import TR05.Defect

/-! Two binary modes in order three give a polynomial dependence of
three tangent blocks, regardless of the size of the remaining mode. -/
noncomputable section
set_option autoImplicit false
open NLA.Statements.TR06
namespace TR05
namespace BinaryThree

variable {n : Fin 3 → ℕ}

private def minor {m : ℕ} (h : 2 ≤ m) (f g : Fin m → ℝ) : ℝ :=
  f ⟨0,by omega⟩ * g ⟨1,by omega⟩ - f ⟨1,by omega⟩ * g ⟨0,by omega⟩

private theorem relation {m : ℕ} (h : 2 ≤ m) (hm : m = 2) (f g k : Fin m → ℝ)
    (i : Fin m) :
    minor h f g * k i = minor h k g * f i + minor h f k * g i := by
  have hi : i = ⟨0,by omega⟩ ∨ i = ⟨1,by omega⟩ := by
    have : i.val = 0 ∨ i.val = 1 := by omega
    exact this.imp Fin.ext Fin.ext
  rcases hi with rfl | rfl <;> unfold minor <;> ring

private theorem threeEntry {a b e : Fin 3} (hab : a ≠ b) (hae : a ≠ e) (hbe : b ≠ e)
    (f u : ∀ j, Fin (n j) → ℝ) (q : Entry n) :
    OuterVariation f u q =
      u a (q a) * f b (q b) * f e (q e) +
      f a (q a) * u b (q b) * f e (q e) +
      f a (q a) * f b (q b) * u e (q e) := by
  have hu : (Finset.univ : Finset (Fin 3)) = {a,b,e} := by
    symm
    apply (Finset.card_eq_iff_eq_univ _).mp
    simp [hab,hae,hbe]
  simp only [OuterVariation,PiLp.toLp_apply,hu]
  simp [hab,hae,hbe,hab.symm,hae.symm,hbe.symm]
  ring

variable (hn : ∀ j, 2 ≤ n j)

/-- At each binary mode the rescaled third vector equals the sum of
the first two. The resulting matrix identity is absorbed in changes
of the first two factors of term zero and the remaining factor of
terms one and two. -/
private def motion (a b e : Fin 3) (p : Factors n) : Factors n := fun i j t =>
  if i = 0 then
    if j = a then
      -(minor (hn a) (p 0 a) (p 1 a)) * minor (hn b) (p 2 b) (p 1 b) * p 2 j t
    else if j = b then
      -(minor (hn a) (p 2 a) (p 1 a)) * minor (hn b) (p 0 b) (p 2 b) * p 1 j t
    else 0
  else if j = e then
    if i = 1 then
      -(minor (hn a) (p 0 a) (p 2 a)) * minor (hn b) (p 0 b) (p 2 b) * p 0 j t
    else
      minor (hn a) (p 0 a) (p 1 a) * minor (hn b) (p 0 b) (p 1 b) * p 0 j t
  else 0

set_option maxHeartbeats 600000 in
private theorem cancels {a b e : Fin 3} (hab : a ≠ b) (hae : a ≠ e) (hbe : b ≠ e)
    (ha : n a = 2) (hb : n b = 2) (p : Factors n) :
    (∑ i : Fin 3, OuterVariation (p i) (motion hn a b e p i)) = 0 := by
  apply PiLp.ext
  intro q
  have ua := relation (hn a) ha (p 0 a) (p 1 a) (p 2 a) (q a)
  have ub := relation (hn b) hb (p 0 b) (p 1 b) (p 2 b) (q b)
  rw [Fin.sum_univ_three]
  simp only [PiLp.add_apply,PiLp.zero_apply,threeEntry hab hae hbe]
  simp [motion,hae,hbe,hab.symm,hae.symm,hbe.symm]
  linear_combination
    (minor (hn b) (p 0 b) (p 2 b) * p 1 b (q b) * p 0 e (q e)) * ua +
    (minor (hn a) (p 0 a) (p 1 a) * p 2 a (q a) * p 0 e (q e)) * ub

end BinaryThree

open BinaryThree in
theorem binaryThree (n : Fin 3 → ℕ) (hn : ∀ j, 2 ≤ n j) (a b : Fin 3)
    (hab : a ≠ b) (ha : n a = 2) (hb : n b = 2) : ¬ GenericComplexIdentifiable n 3 := by
  obtain ⟨e,_,he⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show ({a,b} : Finset (Fin 3)).card < (Finset.univ : Finset (Fin 3)).card by
      simp [hab])
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at he
  have hae : a ≠ e := Ne.symm he.1
  have hbe : b ≠ e := Ne.symm he.2
  let q : Entry n := fun j => ⟨0,by have := hn j; omega⟩
  let g : Factors n := fun i _ t => if i = 1 ∧ t.val = 1 then 2 else 1
  apply defect (by decide) (fun j => by have := hn j; omega) (motion hn a b e) 2 q g
    (cancels hn hab hae hbe ha hb)
  · simp only [threeEntry hab hae hbe]
    simp [motion,hae,hbe,minor]
    fun_prop
  · intro i h
    have hq := congrArg (fun A : Tensor n ℝ => A q) h
    simp [Outer,g,q] at hq
  · rw [threeEntry hab hae hbe]
    norm_num [motion,hae,hbe,minor,g,q]

end TR05
