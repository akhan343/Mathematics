module
public import SP03.SymTracePlaceRows

/-! A sequence of small homogeneous multiplication tables can establish the
two degree-twelve tests. The reductions are valid modulo the precise Macaulay
row span. Adjacent tables produce commutation rows automatically. -/
@[expose] public section
noncomputable section
namespace SP03.SymmetricCut.Place.TracePole.Macaulay.Steps
open Matrix MvPolynomial Module Series.Gauge.Plane.Pole.Compress
set_option maxHeartbeats 800000

abbrev Letter := Reduced 4
variable {K : Type} [Field K] {D : Mat 4 K} (c : Chart D) (polar : Bool)

/-- A relation at degree d may be used if all its multiples by words
of the complementary length are in the final row span. -/
def valid (d : ℕ) : Submodule K (Small K) where
  carrier := {q | ∀ (n : ℕ) (w : Fin n → Letter), n + d = 12 →
    (∏ j, X (w j)) * q ∈ Submodule.span K (Set.range (rows c polar))}
  zero_mem' := by
    intro n w _
    rw [mul_zero]
    exact Submodule.zero_mem _
  add_mem' := by
    intro a b l r n w t
    rw [mul_add]
    exact Submodule.add_mem _ (l n w t) (r n w t)
  smul_mem' := by
    intro a b l n w t
    rw [mul_smul_comm]
    exact Submodule.smul_mem _ _ (l n w t)

theorem raw (i : Index) : generator c polar i ∈ valid c polar (degree i) := by
  intro n w t
  have a : n = 12 - degree i := by omega
  subst n
  exact Submodule.subset_span ⟨⟨i,w⟩,rfl⟩

variable {c polar} {d a b hm : ℕ}

theorem times {q : Small K} (h : q ∈ valid c polar d) (i : Letter) :
    X i * q ∈ valid c polar (d+1) := by
  intro n w t
  have v := h (n+1) (Fin.cons i w) (by omega)
  rw [Fin.prod_univ_succ] at v
  simpa only [Fin.cons_zero,Fin.cons_succ,mul_comm (X i),mul_assoc] using v

abbrev ListOf (n : ℕ) (K : Type) [Field K] := Fin n → Small K
abbrev Coeff (a b : ℕ) (K : Type) := Letter → Fin a → Fin b → K

/-- The table T gives one reduction for each variable times one word. -/
def Table (c : Chart D) (polar : Bool) (d : ℕ)
    (u : ListOf a K) (v : ListOf b K) (T : Coeff a b K) : Prop :=
  ∀ i j, X i * u j - ∑ l, T i j l • v l ∈ valid c polar (d+1)

def cover (c : Chart D) (polar : Bool) (d : ℕ) (u : ListOf a K) :=
  Submodule.span K (Set.range u) ⊔ valid c polar d

variable {u : ListOf a K} {v : ListOf b K} {T : Coeff a b K}

theorem step (t : Table c polar d u v T) {q : Small K} (z : q ∈ cover c polar d u)
    (i : Letter) : X i * q ∈ cover c polar (d+1) v := by
  obtain ⟨x,h,y,g,rfl⟩ := Submodule.mem_sup.mp z
  rw [mul_add]
  refine Submodule.add_mem _ ?_ (Submodule.mem_sup_right (times g i))
  have f : Submodule.span K (Set.range u) ≤
      (cover c polar (d+1) v).comap (LinearMap.mulLeft K (X i)) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    change X i * u j ∈ cover c polar (d+1) v
    refine Submodule.mem_sup.mpr ⟨_,?_,_,t i j,add_sub_cancel _ _⟩
    exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _
      (Submodule.subset_span ⟨l,rfl⟩)
  exact f h

/-- The only starting word is one. Intermediate lists need not be
independent or minimal. -/
inductive Chain (c : Chart D) (polar : Bool) :
    (d : ℕ) → {n : ℕ} → ListOf n K → Prop
  | start : Chain c polar 0 (fun _ : Fin 1 => 1)
  | next {d a b : ℕ} {u : ListOf a K} {v : ListOf b K} {T : Coeff a b K} :
      Chain c polar d u → Table c polar d u v T → Chain c polar (d+1) v

theorem pure (s : Chain c polar d u) (i : Letter) :
    (X i : Small K)^d ∈ cover c polar d u := by
  induction s with
  | start =>
    rw [pow_zero]
    exact Submodule.mem_sup_left (Submodule.subset_span ⟨0,rfl⟩)
  | next _ t ih =>
    rw [pow_succ']
    exact step t ih i

theorem spans {last : ListOf 0 K} (s : Chain c polar 12 last) : Spans c polar := by
  intro i
  have h := pure s i
  have e : Set.range last = ∅ := by
    ext x
    constructor
    · rintro ⟨j,_⟩
      exact Fin.elim0 j
    · simp
  rw [cover,e,Submodule.span_empty,bot_sup_eq] at h
  simpa using h 0 Fin.elim0 rfl

abbrev Slot (n : ℕ) := Letter × Fin n

/-- The columns in one step are indexed by candidate products, before
choosing a new list. -/
def read (u : ListOf a K) : (Slot a → K) →ₗ[K] Small K where
  toFun z := ∑ s, z s • (X s.1 * u s.2)
  map_add' x y := by simp [add_smul,Finset.sum_add_distrib]
  map_smul' x y := by simp [Finset.smul_sum,smul_smul]

theorem read_one (u : ListOf a K) (i : Letter) (j : Fin a) :
    read u (Pi.single (i,j) 1) = X i * u j := by
  simp [read,Pi.single_apply,ite_smul]

/-- Reduce a linear combination of columns by an already verified table.
Together with times and raw, this gives reductions of the trace quartic
using linear, quadratic and cubic tables only. -/
theorem combine (t : Table c polar d u v T) (z : Slot a → K) :
    read u z - ∑ l, (∑ s, z s * T s.1 s.2 l) • v l ∈ valid c polar (d+1) := by
  have h : (∑ s, z s • (X s.1 * u s.2 - ∑ l, T s.1 s.2 l • v l)) ∈ valid c polar (d+1) :=
    Submodule.sum_mem _ (fun s _ => (valid c polar (d+1)).smul_mem (z s) (t s.1 s.2))
  simp only [smul_sub,Finset.smul_sum,smul_smul,Finset.sum_sub_distrib] at h
  rw [Finset.sum_comm (f:=fun s l => (z s * T s.1 s.2 l) • v l)] at h
  simpa only [read,LinearMap.coe_mk,AddHom.coe_mk,Finset.sum_smul] using h

/-- To form a generator row in the new product space, reduce the
coefficient of each leading variable on the preceding word list. -/
theorem generator_mem (r : Index) (deg : degree r = d+1)
    (q : Letter → Small K) (z : Slot a → K)
    (split : generator c polar r = ∑ i, X i * q i)
    (h : ∀ i, q i - ∑ j, z (i,j) • u j ∈ valid c polar d) :
    read u z ∈ valid c polar (d+1) := by
  have g := raw c polar r
  rw [deg,split] at g
  have a : (∑ i, X i * (q i - ∑ j, z (i,j) • u j)) ∈ valid c polar (d+1) :=
    Submodule.sum_mem _ (fun i _ => times (h i) i)
  simp only [mul_sub,Finset.mul_sum,mul_smul_comm,Finset.sum_sub_distrib] at a
  have b := (valid c polar (d+1)).sub_mem g a
  rw [sub_sub_cancel] at b
  simpa only [read,LinearMap.coe_mk,AddHom.coe_mk,Fintype.sum_prod_type] using b

/-- The rows obtained by expressing the same two-letter product in
opposite orders with the previous table. -/
def commute (T : Coeff hm a K) (i j : Letter) (r : Fin hm) : Slot a → K :=
  (∑ l, T j r l • Pi.single (i,l) (1:K)) - (∑ l, T i r l • Pi.single (j,l) (1:K))

theorem commute_mem {w : ListOf hm K} {A : Coeff hm a K} (t : Table c polar d w u A)
    (i j : Letter) (r : Fin hm) : read u (commute A i j r) ∈ valid c polar (d+1+1) := by
  have h := (valid c polar (d+1+1)).sub_mem (times (t i r) j) (times (t j r) i)
  simp only [mul_sub,Finset.mul_sum,mul_smul_comm] at h
  rw [mul_left_comm (X j) (X i),sub_sub_sub_cancel_left] at h
  simpa only [commute,map_sub,map_sum,map_smul,read_one] using h

/-- Select the surviving columns after a row reduction. -/
def selected (u : ListOf a K) (sel : Fin b → Slot a) : ListOf b K :=
  fun l => X (sel l).1 * u (sel l).2

def reduction (sel : Fin b → Slot a) (T : Coeff a b K) (i : Letter) (j : Fin a) :
    Slot a → K :=
  Pi.single (i,j) 1 - ∑ l, T i j l • Pi.single (sel l) (1:K)

/-- Each block only needs row memberships in its own product space.
The input rows must themselves have been justified, for example by
commute_mem or by reducing one of the original generator rows. -/
theorem table_of_rows {ι : Type} (R : ι → Slot a → K) (sel : Fin b → Slot a)
    (h : ∀ r, read u (R r) ∈ valid c polar (d+1))
    (s : ∀ i j, reduction sel T i j ∈ Submodule.span K (Set.range R)) :
    Table c polar d u (selected u sel) T := by
  have e : Submodule.span K (Set.range R) ≤ (valid c polar (d+1)).comap (read u) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨r,rfl⟩
    exact h r
  intro i j
  have g : read u (reduction sel T i j) ∈ valid c polar (d+1) := e (s i j)
  have a (l : Fin b) : read u (Pi.single (sel l) 1) = selected u sel l :=
    read_one u (sel l).1 (sel l).2
  simpa only [reduction,map_sub,map_sum,map_smul,read_one,a] using g

open SymmetricCut.Compressed

theorem finish (law : Law marked) {u v : ListOf 0 SymRank.k}
    (nil : Chain Marked.chart false 12 u) (polar : Chain Marked.chart true 12 v)
    (base : finrank SymRank.k (SymRank.U Marked.chart) ≤ 3423)
    (affine : SymRank.Inputs Marked.chart) : GenericCount 4 31392 :=
  Macaulay.finish law (spans nil) (spans polar) base affine

#print axioms raw
#print axioms combine
#print axioms generator_mem
#print axioms commute_mem
#print axioms table_of_rows
#print axioms spans
#print axioms finish
end SP03.SymmetricCut.Place.TracePole.Macaulay.Steps
end
