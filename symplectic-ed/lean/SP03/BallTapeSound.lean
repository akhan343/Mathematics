module
public import SP03.BallTape

/-! What remains to verify after checking the integer tape. Each row must be realized at the same matrix U. -/
@[expose] public section
noncomputable section
namespace SP03.Ball
open Matrix Metric PrimeLift

namespace Tape
abbrev first : Entry 4 := (.inl 0,.inl 0)

/-- These are just the matrix and coordinate side conditions.
There is no root or separation hypothesis. -/
structure Realizes (U : ComplexMat 4) (z : ℕ) (x : Coords 4) (P : Table 4) : Prop where
  coord : (center z:ℝ) = ((x first).re+65536)*radix
  rows : ∀ i, (∑ j, box (P i j))*((unpack z).inverse:ℝ)≤(unpack z).rows
  residual : ∀ i, box (read P (eqs U (matrixOf x)) i)*
    ((unpack z).inverse*((unpack z).data:ℝ)^2)≤(unpack z).residual
  jac : ∀ i, (∑ j, box (errorMap (read P) U (matrixOf x) (unit j) i))*
    ((unpack z).inverse*((unpack z).data:ℝ))≤(unpack z).defect

def Input (U : ComplexMat 4) (xs : List ℕ) :=
  ∀ z∈xs, ∃ x P, Realizes U z x P

variable {z w l r n : ℕ} {U : ComplexMat 4} {xs : List ℕ} {x y : Coords 4} {P Q : Table 4}

theorem size_radius (h : safe z) :
    1/((unpack z).radius:ℝ)*radix=width z := by
  have e : (0:ℝ)<(unpack z).radius := by exact_mod_cast h.2.2.2.1
  have u : (width z:ℝ)*(unpack z).radius=radix := by exact_mod_cast h.1
  rw [div_mul_eq_mul_div,one_mul,div_eq_iff e.ne',u]

theorem ordered (a : safe z) (b : safe w) (t : before (upper z) w)
    (g : Realizes U z x P) (h : Realizes U w y Q) :
    ((unpack z).record x P).Apart ((unpack w).record y Q) := by
  refine ⟨first,Or.inl ?_⟩
  rw [Complex.sub_re]
  apply lt_of_lt_of_le _ (neg_le_abs _)
  apply (mul_lt_mul_iff_left₀ (show (0:ℝ)<radix by norm_num [radix])).mp
  change (1/((unpack z).radius:ℝ)+1/((unpack w).radius:ℝ))*radix<_
  rw [add_mul,size_radius a,size_radius b]
  unfold before upper at t
  have v : (center z:ℝ)+width z+width w<center w := by exact_mod_cast t
  rw [g.coord,h.coord] at v
  dsimp only [Scale.record]
  linarith only [v]

theorem swap {p q : Record 4} (h : p.Apart q) : q.Apart p := by
  obtain ⟨i,v⟩ := h
  exact ⟨i, by rw [add_comm,← neg_sub,Complex.neg_re,Complex.neg_im,abs_neg,abs_neg]; exact v⟩

theorem result (v : Range l r n xs) (e : Input U xs) :
    ∃ p : Fin n → Record 4, Checked U p := by
  have sz := v.size
  subst n
  choose X A f using fun i => e _ (xs.get_mem i)
  let p (i : Fin xs.length) := (unpack (xs.get i)).record (X i) (A i)
  have s (i : Fin xs.length) := v.good _ (xs.get_mem i)
  have gap (i j : Fin xs.length) (t : i<j) : (p i).Apart (p j) :=
    ordered (s i) (s j) (List.pairwise_iff_get.mp v.order _ _ t) (f i) (f j)
  refine ⟨p,fun i => ?_,fun i j h => ?_⟩
  · exact Scale.sufficient _ (s i).2 (f i).rows (f i).residual (f i).jac
  · exact (lt_or_gt_of_ne h).elim (gap i j) (fun a => swap (gap j i a))

theorem count (v : Range l r n xs) (e : Input U xs) : n ≤ edDegree 4 := by
  obtain ⟨p,t⟩ := result v e
  exact Ball.lower t

end Tape

end SP03.Ball
end
