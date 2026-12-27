module
public import Transfer.JacBridge
public import Transfer.Formula
public import MatrixCertificates.MultiplicationClassifyResult

/-! A smaller exact decision at six multiplications. The three charts
are projected independently, then their union is tested for density.
This is a reduction to an integer calculation, not an evaluation of it. -/
@[expose] public section
namespace MF25.QE.Three
open MultiplicationBudget Rank32 Classify32 Polynomial

def circuit (s : Shape) : U (Fin 35) :=
  wire s (fun i => .C (.var i)) .X

theorem eval_circuit (s : Shape) (t : Fin 35 → ℝ) :
    U.eval t (circuit s) = wire s (fun j => C (t j)) X := by
  rw [circuit,wire_map s (U.eval t) (U.eval_add t) (U.eval_mul t)]
  simp only [Function.comp_def,U.eval,E.eval]

def chart (s : Shape) : Tree (Fin 33) Bool :=
  engine.projectMany 35 (reverse (matchRows (circuit s) 32))

theorem chart_eval (s : Shape) (y : Vec 32) :
    Tree.eval y (chart s) = true ↔
    y (Fin.last 32) ≠ 0 ∧ ∃ t : Fin 35 → ℝ, ∀ i : Fin 33,
      y i = (wire s (fun j => C (t j)) X).coeff i := by
  rw [chart,eval_reverse]
  simp only [eval_matchRows,eval_circuit]
  constructor
  · rintro ⟨t,h,e⟩
    exact ⟨by rw [← e]; exact coeff_ne_zero_of_eq_degree h,t,fun i => (e i).symm⟩
  · rintro ⟨h,t,e⟩
    rw [e] at h
    have le := wire_degree s t
    exact ⟨t,degree_eq_of_le_of_coeff_ne_zero (natDegree_le_iff_degree_le.mp le) h,
      fun i => (e i).symm⟩

def unionTree : Tree (Fin 33) Bool :=
  (chart .square16).either fun _ =>
    (chart .product20).either fun _ => chart .product24

theorem eval_union (y : Vec 32) :
    Tree.eval y unionTree = true ↔ y ∈ dominantOutputs := by
  simp only [unionTree,Tree.eval_either,chart_eval,dominantOutputs,Set.mem_ofPred_eq]
  constructor
  · rintro (⟨a,t,b⟩|⟨a,t,b⟩|⟨a,t,b⟩)
    · exact ⟨a,.square16,t,b⟩
    · exact ⟨a,.product20,t,b⟩
    · exact ⟨a,.product24,t,b⟩
  · rintro ⟨a,s,t,b⟩
    cases s with
    | square16 => exact .inl ⟨a,t,b⟩
    | product20 => exact .inr (.inl ⟨a,t,b⟩)
    | product24 => exact .inr (.inr ⟨a,t,b⟩)

theorem dense_iff : Dense dominantOutputs ↔ d 6 = 32 := by
  rw [d_eq_XuWang,AlgebraicBoundary.d_six,dSix_eq_32_iff_three_charts]
  constructor
  · exact fun h x _ => h x
  · intro h
    have hd := (MvPolynomial.X (R := ℝ) (Fin.last 32)).dense_setOf_eval_ne_zero
      (MvPolynomial.X_ne_zero _)
    have incl : {x : Vec 32 | MvPolynomial.eval x (MvPolynomial.X (Fin.last 32)) ≠ 0} ⊆
        closure dominantOutputs := fun x hx => h x (by simpa using hx)
    have hc := closure_minimal incl isClosed_closure
    rw [hd.closure_eq] at hc
    exact fun x => hc (Set.mem_univ x)

def bit : Bool := !anyPoint unionTree.hole

theorem bit_iff : bit = true ↔ d 6 = 32 := by
  have e : {v | Tree.eval v unionTree = true} = dominantOutputs := Set.ext eval_union
  rw [← dense_iff,← e,Tree.dense_iff,← anyPoint_iff,bit]
  simp

theorem value : d 6 = 30 + 2 * bit.toNat := by
  have h := six_values.1
  cases e : bit with
  | false =>
    have hn : d 6 ≠ 32 := fun k => by have := bit_iff.mpr k; simp [e] at this
    exact h.resolve_right hn
  | true => exact bit_iff.mp e

#print axioms MF25.QE.Three.bit_iff
#print axioms MF25.QE.Three.value
end MF25.QE.Three
