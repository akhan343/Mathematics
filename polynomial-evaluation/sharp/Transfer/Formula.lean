module
public import MF25.GenericExact
public import Transfer.Interior
public import Transfer.Program
public import Transfer.Line
public import Transfer.Sturm

/-! An executable finite formula for the MF-25 function.
No numerical certificates or choice of a generic input are used. -/
@[expose] public section
namespace MF25.QE
open Polynomial

def engine : Engine where
  line := fun Q g => line query Q g
  correct := fun v Q g => eval_line query eval_query v Q g

variable {σ : Type} {n : ℕ}

def allZero : {k : ℕ} → (Fin k → E σ) → Tree σ Bool
  | 0, _ => .leaf true
  | k+1, f => .branch (f 0) fun s =>
    if s = 0 then allZero (k := k) (fun i => f i.succ) else .leaf false

@[simp] theorem eval_allZero (v : σ → ℝ) (f : Fin n → E σ) :
    Tree.eval v (allZero f) = true ↔ ∀ i, E.eval v (f i) = 0 := by
  induction n with
  | zero => simp [allZero]
  | succ k ih =>
    rw [allZero,Tree.eval,Fin.forall_fin_succ]
    simp only [sign_eq_zero_iff]
    split
    · rename_i h
      rw [ih,and_iff_right h]
    · rename_i h
      simp [h]

def tailZero (p : U σ) (r : ℕ) : Tree σ Bool :=
  allZero fun i : Fin (p.bound - r) => p.coeff (r + 1 + i)

theorem eval_tailZero (v : σ → ℝ) (p : U σ) (r : ℕ) :
    Tree.eval v (tailZero p r) = true ↔ (U.eval v p).degree ≤ (r : WithBot ℕ) := by
  rw [tailZero,eval_allZero,degree_le_iff_coeff_zero]
  simp only [U.eval_coeff,Nat.cast_withBot,WithBot.coe_lt_coe]
  constructor
  · intro h i hi
    by_cases le : i ≤ p.bound
    · have e := h ⟨i-(r+1),by omega⟩
      simpa only [Nat.add_sub_of_le (show r+1 ≤ i by omega)] using e
    exact coeff_eq_zero_of_natDegree_lt ((U.le_bound v p).trans_lt (by omega))
  · exact fun h i => h _ (by omega)

/-- Test the leading *target* coefficient, to share the top output row.
The entire tail must vanish before existential projection. -/
def matchRows (p : U σ) (r : ℕ) : Tree (σ ⊕ Fin (r+1)) Bool :=
  .branch (.var (.inr (Fin.last r))) fun s =>
    if s = 0 then .leaf false else
    (Tree.reindex Sum.inl (tailZero p r)).bind fun ok =>
      if ok then allZero (fun i : Fin (r+1) =>
        (p.coeff i).reindex Sum.inl - E.var (Sum.inr i))
      else .leaf false

theorem eval_matchRows (p : U σ) (r : ℕ) (v : σ → ℝ) (y : Vec r) :
    Tree.eval (Sum.elim v y) (matchRows p r) = true ↔
      (U.eval v p).degree = (r : WithBot ℕ) ∧
        ∀ i : Fin (r+1), (U.eval v p).coeff i = y i := by
  have iff : Tree.eval (Sum.elim v y) (matchRows p r) = true ↔
      y (Fin.last r) ≠ 0 ∧ (U.eval v p).degree ≤ (r : WithBot ℕ) ∧
      ∀ i : Fin (r+1), (U.eval v p).coeff i = y i := by
    simp only [matchRows,Tree.eval,E.eval,Sum.elim_inr,sign_eq_zero_iff]
    split
    · rename_i h
      simp [h]
    rename_i h
    rw [and_iff_right h,Tree.eval_bind,Tree.eval_reindex,Sum.elim_comp_inl]
    split
    · rename_i h'
      rw [and_iff_right ((eval_tailZero v p r).mp h'),eval_allZero]
      simp only [E.eval_sub,E.eval_reindex,Sum.elim_comp_inl,U.eval_coeff,E.eval,
        Sum.elim_inr,sub_eq_zero]
    · rename_i h'
      simp [mt (eval_tailZero v p r).mpr h']
  rw [iff]
  constructor
  · rintro ⟨hn,le,he⟩
    rw [← he] at hn
    exact ⟨le.antisymm (le_degree_of_ne_zero hn),he⟩
  · rintro ⟨d,he⟩
    exact ⟨by rw [← he]; exact coeff_ne_zero_of_eq_degree d,d.le,he⟩

/-- Eliminate the readout first, with its independent low rows first. -/
def reverse (t : Tree (Fin n ⊕ σ) Bool) := t.reindex (Sum.map Fin.rev id)

theorem eval_reverse (t : Tree (Fin n ⊕ σ) Bool) (w : σ → ℝ) :
    Tree.eval w (engine.projectMany n (reverse t)) = true ↔
      ∃ v, Tree.eval (Sum.elim v w) t = true := by
  rw [Engine.eval_projectMany]
  have e (v : Fin n → ℝ) :
      Sum.elim v w ∘ Sum.map Fin.rev id = Sum.elim (v ∘ Fin.rev) w := by
    funext i; cases i <;> rfl
  simp only [reverse,Tree.eval_reindex,e]
  exact ⟨fun ⟨v,h⟩ => ⟨_,h⟩, fun ⟨v,h⟩ => ⟨v ∘ Fin.rev,by simpa [Function.comp_def]⟩⟩

def attained (m r : ℕ) : Tree (Fin (r+1)) Bool :=
  engine.projectMany (slots m) (reverse (matchRows (program m) r))

theorem eval_attained (m r : ℕ) (y : Vec r) :
    Tree.eval y (attained m r) = true ↔ y ∈ outputs m r := by
  rw [attained,eval_reverse]
  simp only [eval_matchRows]
  constructor
  · rintro ⟨v,h,he⟩
    exact ⟨_,(eval_program m _).mpr ⟨v,rfl⟩,h,he⟩
  · rintro ⟨p,hp,h,he⟩
    obtain ⟨v,rfl⟩ := (eval_program m p).mp hp
    exact ⟨v,h,he⟩

/-- Resolve an existential sentence, evaluating the final constants over ℤ. -/
def anyPoint (t : Tree (Fin n) Bool) : Bool :=
  Tree.run (σ:=Empty) Empty.elim (engine.projectMany n (t.reindex Sum.inl))

theorem anyPoint_iff (t : Tree (Fin n) Bool) :
    anyPoint t = true ↔ ∃ v, Tree.eval v t = true := by
  rw [anyPoint,Tree.run_eq,Engine.eval_projectMany]
  simp only [Tree.eval_reindex,Sum.elim_comp_inl]

def covers (m r : ℕ) : Bool := !anyPoint (attained m r).hole

theorem covers_iff (m r : ℕ) : covers m r = true ↔ Covered m r := by
  have h : {v | Tree.eval v (attained m r) = true} = outputs m r :=
    Set.ext (eval_attained m r)
  rw [covered_iff_dense,← h,Tree.dense_iff,← anyPoint_iff,covers]
  simp

/-- Finite search using the unrestricted dimension bound. There is
no monotonicity assumption on the degrees which pass the test. -/
def formula (m : ℕ) : ℕ := Nat.findGreatest (fun r => covers m r = true) (m^2+1)

theorem formula_eq_d (m : ℕ) : formula m = d m := by
  rw [formula,Nat.findGreatest_eq_iff]
  refine ⟨?_,fun _ => (covers_iff m _).mpr (maximum m).1,?_⟩
  · by_cases pos : 1 ≤ d m
    · obtain ⟨K,_,_,p,hp,_,ai⟩ := generic_output (m:=m) (r:=d m)
        (fun bad => bad.blocks (maximum m).1)
      have := raw_count hp pos ai
      omega
    omega
  · exact fun r hr _ h => hr.not_ge ((maximum m).2 ((covers_iff m r).mp h))

#print axioms MF25.QE.eval_attained
#print axioms MF25.QE.anyPoint_iff
#print axioms MF25.QE.covers_iff
#print axioms MF25.QE.formula_eq_d
end MF25.QE
