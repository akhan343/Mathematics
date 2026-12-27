module
public import MF25.Main
public import Transfer.Coeff

/-! # Universal multiplication programs in executable syntax

At step m the register list has m+2 entries. The next product consumes
two new weight vectors, with no degree restrictions. The result is
prepended to the list. One final list of weights reads out the answer.
The correspondence theorem uses the original real model including
redundant steps and arbitrary degree cancellation.
-/
@[expose] public section

namespace MF25.QE
open Polynomial

variable {σ τ : Type} {n k : ℕ}

def E.rename (e : σ → τ) : E σ → E τ
  | .int z => .int z
  | .var i => .var (e i)
  | .add a b => .add (a.rename e) (b.rename e)
  | .neg a => .neg (a.rename e)
  | .mul a b => .mul (a.rename e) (b.rename e)

def U.rename (e : σ → τ) : U σ → U τ
  | .C c => .C (E.rename e c)
  | .X => .X
  | .add a b => .add (a.rename e) (b.rename e)
  | .neg a => .neg (a.rename e)
  | .mul a b => .mul (a.rename e) (b.rename e)
  | .deriv a => .deriv (a.rename e)

@[simp] theorem E.eval_rename (v : τ → ℝ) (e : σ → τ) (p : E σ) :
    E.eval v (E.rename e p) = E.eval (v ∘ e) p := by
  induction p <;> simp_all [E.rename]

@[simp] theorem U.eval_rename (v : τ → ℝ) (e : σ → τ) (p : U σ) :
    U.eval v (U.rename e p) = U.eval (v ∘ e) p := by
  induction p <;> simp_all [U.rename]

namespace Program

def total : (n : ℕ) → (Fin n → U σ) → U σ
  | 0, _ => 0
  | i+1, f => f 0 + total i (fun j => f j.succ)

theorem eval_total (v : σ → ℝ) (p : Fin n → U σ) :
    U.eval v (total n p) = ∑ i, U.eval v (p i) := by
  induction n with
  | zero => simp [total]
  | succ k ih => rw [total,U.eval_add,ih,Fin.sum_univ_succ]

noncomputable def span (p : Fin n → U σ) (v : σ → ℝ) : Space ℝ :=
  Submodule.span ℝ (Set.range fun i => U.eval v (p i))

def lin (p : Fin n → U σ) (e : σ → τ) (w : Fin n → τ) : U τ :=
  total n fun i => U.C (.var (w i)) * U.rename e (p i)

theorem eval_lin (v : τ → ℝ) (p : Fin n → U σ) (e : σ → τ) (w : Fin n → τ) :
    U.eval v (lin p e w) = ∑ i, v (w i) • U.eval (v ∘ e) (p i) := by
  simp [lin,eval_total,smul_eq_C_mul]

theorem lin_mem (v : τ → ℝ) (p : Fin n → U σ) (e : σ → τ) (w : Fin n → τ) :
    U.eval v (lin p e w) ∈ span p (v ∘ e) :=
  (Submodule.mem_span_range_iff_exists_fun ℝ).mpr ⟨v ∘ w,(eval_lin v p e w).symm⟩

def left (p : Fin n → U (Fin k)) : U (Fin (k+(n+n))) :=
  lin p (Fin.castAdd (n+n)) (Fin.natAdd k ∘ Fin.castAdd n)

def right (p : Fin n → U (Fin k)) : U (Fin (k+(n+n))) :=
  lin p (Fin.castAdd (n+n)) (Fin.natAdd k ∘ Fin.natAdd n)

def next (p : Fin n → U (Fin k)) : Fin (n+1) → U (Fin (k+(n+n))) :=
  Fin.cons (left p * right p) (fun i => U.rename (Fin.castAdd (n+n)) (p i))

theorem span_next (v : Fin (k+(n+n)) → ℝ) (p : Fin n → U (Fin k)) :
    span (next p) v = extend (span p (v ∘ Fin.castAdd (n+n)))
      (U.eval v (left p) * U.eval v (right p)) := by
  have h : Set.range (fun i => U.eval v (next p i)) =
      insert (U.eval v (left p) * U.eval v (right p))
        (Set.range fun i => U.eval (v ∘ Fin.castAdd (n+n)) (p i)) := by
    ext f
    simp only [Set.mem_range, Set.mem_insert_iff, Fin.exists_fin_succ,
      next,Fin.cons_zero,Fin.cons_succ,U.eval_rename,U.eval_mul]
    exact or_congr eq_comm Iff.rfl
  rw [span,h,Submodule.span_insert,sup_comm,extend,span]

def inputs : ℕ → ℕ
  | 0 => 0
  | m+1 => inputs m + ((m+2)+(m+2))

def registers : (m : ℕ) → Fin (m+2) → U (Fin (inputs m))
  | 0 => ![1,U.X]
  | m+1 => next (registers m)

theorem append_old (v : Fin k → ℝ) (a : Fin n → ℝ) :
    Fin.append v a ∘ Fin.castAdd n = v := by
  funext i
  exact Fin.append_left _ _ _

theorem registers_correct (m : ℕ) (V : Space ℝ) :
    Reach m V ↔ ∃ v, span (registers m) v = V := by
  induction m generalizing V with
  | zero =>
    have hs (v) : span (registers 0) v = initial ℝ := by
      have h : Set.range (fun i => U.eval v (registers 0 i)) = {1, X} := by
        ext f
        simp [Fin.exists_fin_two,registers,eq_comm]
      rw [span,h,Submodule.span_insert,initial]
    constructor
    · intro h
      cases h
      exact ⟨Fin.elim0,hs _⟩
    · rintro ⟨v,rfl⟩
      rw [hs]
      exact .start
  | succ m ih =>
    change Reach (m+1) V ↔ ∃ v, span (next (registers m)) v = V
    constructor
    · intro h
      cases h with
      | @step _ W base f g hf hg =>
        obtain ⟨v,rfl⟩ := (ih W).mp base
        obtain ⟨a,ha⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hf
        obtain ⟨b,hb⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hg
        refine ⟨Fin.append v (Fin.append a b),?_⟩
        rw [span_next,left,right,eval_lin,eval_lin,append_old]
        simp only [Function.comp_apply,Fin.append_right,Fin.append_left]
        exact congrArg (extend (span (registers m) v)) (congrArg₂ (· * ·) ha hb)
    · rintro ⟨v,rfl⟩
      rw [span_next,left,right]
      exact ((ih _).mpr ⟨v ∘ Fin.castAdd _,rfl⟩).step (lin_mem v _ _ _) (lin_mem v _ _ _)

end Program

def slots (m : ℕ) : ℕ := Program.inputs m + (m+2)

theorem slots_eq (m : ℕ) : slots m = m^2 + 4*m + 2 := by
  have h : Program.inputs m = m^2 + 3*m := by
    induction m with
    | zero => rfl
    | succ n ih => rw [Program.inputs,ih]; ring
  rw [slots,h]
  ring

def program (m : ℕ) : U (Fin (slots m)) :=
  Program.lin (Program.registers m) (Fin.castAdd (m+2)) (Fin.natAdd (Program.inputs m))

open Program in
theorem eval_program (m : ℕ) (p : ℝ[X]) :
    Can m p ↔ ∃ v, U.eval v (program m) = p := by
  constructor
  · intro h
    obtain ⟨V,hV,hp⟩ := h.full
    obtain ⟨v,rfl⟩ := (registers_correct m _).mp hV
    obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hp
    refine ⟨Fin.append v c,?_⟩
    change U.eval (Fin.append v c) (lin (registers m)
      (Fin.castAdd (m+2)) (Fin.natAdd (inputs m))) = p
    rw [eval_lin,append_old]
    simp only [Fin.append_right]
    exact hc
  · rintro ⟨v,rfl⟩
    exact ⟨m,le_rfl,_,(registers_correct m _).mpr ⟨v ∘ Fin.castAdd _,rfl⟩,
      lin_mem v _ _ _⟩

#print axioms MF25.QE.eval_program

end MF25.QE
