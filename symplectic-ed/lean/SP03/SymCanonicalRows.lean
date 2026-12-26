module
public import SP03.SymCanonical

/-! Local row certificates for the second pass of homogeneous multiplication.
Eliminate only in the coordinates of canonical products. The proof admits
any sufficient subset of the commutation rows, and extra generator rows. -/
@[expose] public section
noncomputable section
namespace SP03.SymmetricCut.Place.TracePole.Macaulay.Steps.Canonical
open Matrix MvPolynomial Series.Gauge.Plane.Pole.Compress
set_option maxHeartbeats 300000
variable {K ι : Type} [Field K] {D : Mat 4 K} {c : Chart D} {polar : Bool}
    {a b d z y : ℕ} {u : ListOf a K} {v : ListOf b K} {w : ListOf z K}
    {T : Coeff a b K} {R : Coeff b z K} {s : Fin b → Slot a}
    {ord : Letter → ℕ} {slots : Fin z → Slot b}
    {keep : Fin y → Fin z} {A : Matrix (Fin z) (Fin y) K}
    {M : Matrix ι (Fin z) K} {V : Coeff b y K}

/-- E selects the surviving columns, so that 1 - A E contains the
relations one needs for a candidate reduction matrix A. -/
def pick (K : Type) [Field K] (keep : Fin y → Fin z) : Matrix (Fin y) (Fin z) K :=
  Matrix.of fun j => Pi.single (keep j) 1

def Spanned (M : Matrix ι (Fin z) K) (keep : Fin y → Fin z)
    (A : Matrix (Fin z) (Fin y) K) : Prop :=
  ∀ l, (1 - A * pick K keep : Matrix (Fin z) (Fin z) K) l ∈ Submodule.span K (Set.range M)

/-- A direct certificate with one linear combination per canonical slot. -/
theorem spanned_of_matrix [Fintype ι] (L : Matrix (Fin z) ι K)
    (cert : L * M = 1 - A * pick K keep) : Spanned M keep A := by
  intro l
  rw [← cert]
  have e : (L*M : Matrix (Fin z) (Fin z) K) l = ∑ r, L l r • M r := by
    ext j
    simp only [Matrix.mul_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  rw [e]
  exact Submodule.sum_mem _ fun r _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨r,rfl⟩)

theorem Spanned.reduce (span : Spanned M keep A)
    (h : ∀ r, evaluate w (M r) ∈ valid c polar d) (l : Fin z) :
    w l - ∑ j, A l j • w (keep j) ∈ valid c polar d := by
  have sub : Submodule.span K (Set.range M) ≤ (valid c polar d).comap (evaluate w) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨r,rfl⟩
    exact h r
  have e : (1 - A * pick K keep : Matrix (Fin z) (Fin z) K) l =
      Pi.single l 1 - ∑ j, A l j • Pi.single (keep j) (1:K) := by
    ext k
    simp only [Matrix.sub_apply,Matrix.one_apply,Matrix.mul_apply,pick,Matrix.of_apply,
      Pi.sub_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.single_apply,eq_comm (a:=l)]
  have v : evaluate w ((1 - A * pick K keep : Matrix (Fin z) (Fin z) K) l) ∈ valid c polar d := sub (span l)
  simpa only [e,map_sub,map_sum,map_smul,evaluate_one] using v

/-- One can multiply the first pass by the canonical reduction matrix. -/
def post (R : Coeff b z K) (A : Matrix (Fin z) (Fin y) K) : Coeff b y K :=
  fun i j => ∑ l, R i j l • A l

theorem table_of_span (r : Table c polar d v w R)
    (h : ∀ k, evaluate w (M k) ∈ valid c polar (d+1)) (span : Spanned M keep A) :
    Table c polar d v (w ∘ keep) (post R A) := by
  intro i j
  have p : (∑ l, R i j l • (w l - ∑ m, A l m • w (keep m))) ∈ valid c polar (d+1) :=
    Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (span.reduce h l)
  simp only [smul_sub,Finset.smul_sum,smul_smul,Finset.sum_sub_distrib] at p
  rw [Finset.sum_comm (f:=fun l m => (R i j l * A l m) • w (keep m))] at p
  have q := (valid c polar (d+1)).add_mem (r i j) p
  rw [sub_add_sub_cancel] at q
  simpa only [post,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_smul,
    Function.comp_apply] using q

/-- Alternatively check the second pass by its recursion, as in the C++
implementation. The initial values on canonical products are the rows
of the matrix A after elimination. -/
def Starts (ord : Letter → ℕ) (s : Fin b → Slot a) (slots : Fin z → Slot b)
    (A : Matrix (Fin z) (Fin y) K) (V : Coeff b y K) : Prop :=
  ∀ i j, ord i ≤ ord (s j).1 → ∃ l, slots l = (i,j) ∧ V i j = A l

theorem second (t : Table c polar d u (selected u s) T)
    (h : ∀ k, evaluate (selected (selected u s) slots) (M k) ∈ valid c polar (d+1+1))
    (span : Spanned M keep A) (sw : Swaps ord s T V)
    (start : Starts ord s slots A V) :
    Table c polar (d+1) (selected u s) (selected (selected u s) (slots ∘ keep)) V := by
  apply extend t sw
  intro i j le
  obtain ⟨l,e,r⟩ := start i j le
  rw [r]
  simpa only [selected,e,Function.comp_apply] using span.reduce h l

/-- Arbitrarily chosen commutation rows. No minimality, ordering or
exhaustiveness of the row list is required. -/
def differences (T : Coeff a b K) (R : Coeff b z K)
    (jobs : ι → Letter × Letter × Fin a) : Matrix ι (Fin z) K :=
  Matrix.of fun l => difference T R (jobs l).1 (jobs l).2.1 (jobs l).2.2

theorem passes (t : Table c polar d u (selected u s) T) (sw : Swaps ord s T R)
    (fix : Fixed ord s slots R) (jobs : ι → Letter × Letter × Fin a)
    (span : Spanned (differences T R jobs) keep A)
    (sw' : Swaps ord s T V) (start : Starts ord s slots A V) :
    Table c polar (d+1) (selected u s) (selected (selected u s) (slots ∘ keep)) V := by
  apply second t _ span sw' start
  intro k
  exact difference_mem t (table t sw fix) (jobs k).1 (jobs k).2.1 (jobs k).2.2

theorem next (chain : Chain c polar (d+1) (selected u s))
    (t : Table c polar d u (selected u s) T) (sw : Swaps ord s T R)
    (fix : Fixed ord s slots R) (jobs : ι → Letter × Letter × Fin a)
    (span : Spanned (differences T R jobs) keep A) :
    Chain c polar (d+1+1) (selected (selected u s) (slots ∘ keep)) := by
  have r := table t sw fix
  have H (k : ι) : evaluate (selected (selected u s) slots) ((differences T R jobs) k) ∈
      valid c polar (d+1+1) :=
    difference_mem t r (jobs k).1 (jobs k).2.1 (jobs k).2.2
  have p := table_of_span r H span
  change Chain c polar (d+1+1) (selected (selected u s) slots ∘ keep)
  exact Chain.next (T:=post R A) chain p

#print axioms spanned_of_matrix
#print axioms table_of_span
#print axioms passes
#print axioms next
end SP03.SymmetricCut.Place.TracePole.Macaulay.Steps.Canonical
end
