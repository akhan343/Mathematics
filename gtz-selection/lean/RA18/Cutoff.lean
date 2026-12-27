module
public import RA18.Grid
public import RA18.Height
public import RA18.HeightDesign
public import RA18.HeightPolynomial
public import RA18.Penalty
@[expose] public section
/-! Every fixed-rank question is equivalent to one explicitly sized finite
integer problem. The size here comes from a polynomial with slack variables. -/
open Matrix Finset Polynomial
noncomputable section
namespace RA18
namespace Penalty
variable {ι : Type} [Fintype ι] [DecidableEq ι]

def equationFor (g p : Expr ι) : ℤ[X] :=
  output (table g p (exponent g p)) (2 * fuel g (exponent g p))

omit [DecidableEq ι] in
lemma vector_ne_zero {d : ℕ} (hd : 0 < d) (z : ι → ℝ) : vector d z ≠ 0 := by
  intro h
  have hh := congrFun h (fun _ => ⟨0,hd⟩)
  simp [vector,term] at hh

theorem annihilates (g p : Expr ι) (v : ℝ) (h : Attains g p v) :
    equationFor g p ≠ 0 ∧ ev v (equationFor g p) = 0 := by
  have hd : 0 < exponent g p := Nat.succ_pos _
  obtain ⟨t,z,ht,ht0,hy,he⟩ := station g p v h _ hd
  exact output_correct _ _ t (fun n => val g (z n)) v ht ht0 hy fun n =>
    ⟨_,vector_ne_zero hd (z n),table_eval g p rfl (z n) (t n) (he n)⟩

end Penalty
namespace Height
open Penalty
variable {r m n H : ℕ}

def designEquation (m r : ℕ) := equationFor (objective m r) (penalty m r)

def gridHeight (r : ℕ) :=
  4 + ∑ m ∈ range (Higher.count r + 1), weight (designEquation m r)

def cutoff (r : ℕ) := rowsNeeded r (gridHeight r)

theorem polynomial (hr : 0 < r) : HasPolynomial r (gridHeight r) := by
  obtain ⟨m,hm,h⟩ := exists_design hr
  obtain ⟨hne,he⟩ := annihilates _ _ _ h
  refine ⟨designEquation m r,hne,?_,he⟩
  have hh := single_le_sum (f := fun i => weight (designEquation i r))
    (fun i _ => Nat.zero_le _) (mem_range.mpr (Nat.lt_succ_of_le hm))
  exact hh.trans (Nat.le_add_left _ _)

theorem algebraic (hr : 0 < r) : IsAlgebraic ℤ (ceilingSq r) := by
  obtain ⟨q,hq,_,he⟩ := polynomial hr
  have h : IsAlgebraic ℤ (1 - (ceilingSq r)⁻¹) := by
    refine ⟨q,hq,?_⟩
    rw [aeval_def]
    exact he
  have k := (show IsAlgebraic ℤ (1 : ℝ) from isAlgebraic_one).sub h
  rw [sub_sub_cancel,IsAlgebraic.inv_iff] at k
  exact k

theorem cutoff_size (hr : 0 < r) : 8 ≤ cutoff r ∧ r < cutoff r := by
  have h : 4 ≤ gridHeight r := Nat.le_add_right _ _
  exact ⟨Nat.mul_le_mul (show 2 ≤ 2 * Higher.count r by
    have := hr.trans_le (rank_le_count r)
    omega) h, enough_rows hr (by omega)⟩


def witness (n r : ℕ) : Prop :=
  ∃ Z : Matrix (Fin n) (Fin r) ℤ, Grid.good Z ∧ (Set.range Z).ncard ≤ Higher.count r

theorem transfer (hr : 0 < r) (hp : HasPolynomial r H)
    (hn : n = rowsNeeded r H) (h8 : 8 ≤ n) (hsize : r < n) :
    (∃ m, r < m ∧ ¬ statement m r) ↔ witness n r := by
  constructor
  · rintro ⟨m,hm,h⟩
    obtain ⟨U,ho,hd,hg⟩ := sparse_margin hr hp hm h hn
    obtain ⟨hc,hs⟩ := Grid.certificate h8 hsize.le U ho hg
    exact ⟨_,hc,hs.trans hd⟩
  · rintro ⟨Z,hZ,_⟩
    exact ⟨n,hsize,Grid.sound (hr.trans hsize) hZ⟩

theorem fixed_rank_iff (hr : 0 < r) :
    (∀ m, r < m → statement m r) ↔ ¬ witness (cutoff r) r := by
  obtain ⟨h8,hs⟩ := cutoff_size hr
  rw [← transfer (n := cutoff r) hr (polynomial hr) rfl h8 hs]
  simp

theorem single_size (hr : 0 < r) :
    (∀ m, r < m → statement m r) ↔ statement (cutoff r) r := by
  have hs := (cutoff_size hr).2
  refine ⟨fun h => h _ hs,fun h => (fixed_rank_iff hr).mpr ?_⟩
  rintro ⟨Z,hZ,_⟩
  exact Grid.sound (hr.trans hs) hZ h

theorem conjecture_iff : Conjecture ↔ ∀ r, 0 < r → ¬ witness (cutoff r) r :=
  ⟨fun h r hr => (fixed_rank_iff hr).mp fun m hm => h m r hr hm,
    fun h m r hr hm => (fixed_rank_iff hr).mpr (h r hr) m hm⟩

#print axioms polynomial
#print axioms algebraic
#print axioms fixed_rank_iff
#print axioms single_size
#print axioms conjecture_iff
end Height
end RA18
