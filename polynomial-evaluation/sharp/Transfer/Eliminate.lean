module
public import Transfer.Prune

/-! Eliminate a variable by projecting the accepting paths of a ternary
sign tree. The same transformation handles arbitrary quantifier alternation. -/
@[expose] public section
namespace MF25.QE
open Polynomial

variable {σ τ α : Type}

def E.reindex (f : σ → τ) : E σ → E τ
  | .int c => .int c
  | .var i => .var (f i)
  | .add a b => .add (a.reindex f) (b.reindex f)
  | .neg a => .neg (a.reindex f)
  | .mul a b => .mul (a.reindex f) (b.reindex f)

@[simp] theorem E.eval_reindex (v : τ → ℝ) (f : σ → τ) (p : E σ) :
    E.eval v (p.reindex f) = E.eval (v ∘ f) p := by
  induction p <;> simp_all [reindex,Function.comp_def]

def Tree.reindex (f : σ → τ) : Tree σ α → Tree τ α
  | .leaf a => .leaf a
  | .branch p t => .branch (p.reindex f) (fun s => (t s).reindex f)

@[simp] theorem Tree.eval_reindex (v : τ → ℝ) (f : σ → τ) (t : Tree σ α) :
    Tree.eval v (t.reindex f) = Tree.eval (v ∘ f) t := by
  induction t <;> simp_all [reindex]

def E.uni : E (Option σ) → U σ
  | .int c => .C (.int c)
  | .var none => .X
  | .var (some i) => .C (.var i)
  | .add a b => .add a.uni b.uni
  | .neg p => .neg p.uni
  | .mul a b => .mul a.uni b.uni

def push (v : σ → ℝ) (x : ℝ) : Option σ → ℝ := fun i => i.elim x v

@[simp] theorem E.eval_uni (v : σ → ℝ) (x : ℝ) (p : E (Option σ)) :
    (U.eval v p.uni).eval x = E.eval (push v x) p := by
  induction p with
  | var i => cases i <;> simp [uni,push]
  | _ => simp_all [uni]

/-- Recognize cancellations of all positive powers. This is only a
sufficient test when free parameters remain. -/
def E.literalZero : E σ → Bool
  | .int z => z == 0
  | _ => false

theorem E.literalZero_ok (v : σ → ℝ) {p : E σ} (h : p.literalZero = true) :
    E.eval v p = 0 := by
  cases p <;> simp_all [literalZero]

def E.independent (p : E (Option σ)) : Bool :=
  decide (∀ i : Fin p.uni.bound, (p.uni.coeff (i.val+1)).fold.literalZero = true)

theorem E.independent_ok (v : σ → ℝ) {p : E (Option σ)} (h : p.independent = true)
    (x : ℝ) : E.eval (push v x) p = E.eval v (p.uni.coeff 0) := by
  rw [← E.eval_uni,U.eval_coeff]
  have e : (U.eval v p.uni).natDegree = 0 := by
    apply Nat.eq_zero_of_le_zero
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    rintro (_|i) hi
    · omega
    by_cases le : i < p.uni.bound
    · rw [← U.eval_coeff,← E.eval_fold]
      exact E.literalZero_ok v ((of_decide_eq_true h : ∀ i : Fin p.uni.bound, _) ⟨i,le⟩)
    exact Polynomial.coeff_eq_zero_of_natDegree_lt ((U.le_bound v p.uni).trans_lt (by omega))
  exact (congrArg (Polynomial.eval x) (eq_C_of_natDegree_eq_zero e)).trans Polynomial.eval_C

structure Engine where
  line : {σ : Type} → {n : ℕ} → (Fin n → U σ) → ((Fin n → SignType) → Bool) → Tree σ Bool
  correct : ∀ {σ : Type} {n : ℕ} (v : σ → ℝ) (Q : Fin n → U σ)
      (g : (Fin n → SignType) → Bool), Tree.eval v (line Q g) = true ↔
        ∃ x : ℝ, g (fun i => SignType.sign ((U.eval v (Q i)).eval x)) = true

def Tree.either (a : Tree σ Bool) (b : Unit → Tree σ Bool) : Tree σ Bool :=
  a.bind fun s => if s then .leaf true else b ()

@[simp] theorem Tree.eval_either (v : σ → ℝ) (a : Tree σ Bool) (b : Unit → Tree σ Bool) :
    Tree.eval v (a.either b) = true ↔ Tree.eval v a = true ∨ Tree.eval v (b ()) = true := by
  simp only [either,eval_bind]
  cases eval v a <;> simp

abbrev Path (σ : Type) := List (E (Option σ) × SignType)
def Holds (v : σ → ℝ) (x : ℝ) (l : Path σ) :=
  ∀ a ∈ l, SignType.sign (E.eval (push v x) a.1) = a.2

namespace Engine
variable (M : Engine)
def checkPath (l : Path σ) : Tree σ Bool :=
  M.line (n := l.length) (fun i => (l.get i).1.uni)
    (fun s => decide (∀ i, s i = (l.get i).2))

theorem eval_checkPath (v : σ → ℝ) (l : Path σ) :
    Tree.eval v (M.checkPath l) = true ↔ ∃ x, Holds v x l := by
  rw [checkPath,M.correct]
  simp only [decide_eq_true_eq,E.eval_uni]
  apply exists_congr
  intro x
  constructor
  · intro h a ha
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp ha
    exact h i
  · exact fun h i => h _ (List.get_mem _ _)

def paths : Tree (Option σ) Bool → Path σ → Tree σ Bool
  | .leaf b, l => if b then M.checkPath l else .leaf false
  | .branch p k, l =>
    if p.independent then
      Tree.test (p.uni.coeff 0).fold (fun s => paths (k s) l)
    else
      (paths (k .zero) ((p,.zero)::l)).either fun _ =>
        (paths (k .neg) ((p,.neg)::l)).either fun _ => paths (k .pos) ((p,.pos)::l)

theorem eval_paths (v : σ → ℝ) (t : Tree (Option σ) Bool) (l : Path σ) :
    Tree.eval v (M.paths t l) = true ↔
      ∃ x, Holds v x l ∧ Tree.eval (push v x) t = true := by
  induction t generalizing l with
  | leaf b => cases b <;> simp [paths,eval_checkPath]
  | branch p k ih =>
    rw [paths]
    split
    · rename_i hb
      have h := E.independent_ok v hb
      simp only [Tree.eval_test,E.eval_fold,ih,Tree.eval,h]
    simp only [Tree.eval_either,ih,Tree.eval,Holds,List.forall_mem_cons]
    constructor
    · rintro (⟨x,⟨h,hx⟩,e⟩|⟨x,⟨h,hx⟩,e⟩|⟨x,⟨h,hx⟩,e⟩) <;>
        exact ⟨x,hx,by rw [h]; exact e⟩
    · rintro ⟨x,hx,e⟩
      cases h : SignType.sign (E.eval (push v x) p) with
      | zero => exact Or.inl ⟨x,⟨h,hx⟩,by rwa [h] at e⟩
      | neg => exact Or.inr (Or.inl ⟨x,⟨h,hx⟩,by rwa [h] at e⟩)
      | pos => exact Or.inr (Or.inr ⟨x,⟨h,hx⟩,by rwa [h] at e⟩)

def project (t : Tree (Option σ) Bool) := (M.paths t.trim []).trim

@[simp] theorem eval_project (v : σ → ℝ) (t : Tree (Option σ) Bool) :
    Tree.eval v (M.project t) = true ↔ ∃ x, Tree.eval (push v x) t = true := by
  simp [project,eval_paths,Holds]

def dropVar {n : ℕ} : Fin (n+1) ⊕ σ → Option (Fin n ⊕ σ)
  | .inl i => Fin.cases none (fun j => some (.inl j)) i
  | .inr x => some (.inr x)

def projectMany : (n : ℕ) → Tree (Fin n ⊕ σ) Bool → Tree σ Bool
  | 0, t => t.reindex (Sum.elim Fin.elim0 id)
  | n+1, t => projectMany n (M.project (t.reindex dropVar))

theorem eval_projectMany (v : σ → ℝ) (n : ℕ) (t : Tree (Fin n ⊕ σ) Bool) :
    Tree.eval v (M.projectMany n t) = true ↔
      ∃ z : Fin n → ℝ, Tree.eval (Sum.elim z v) t = true := by
  induction n with
  | zero =>
    rw [projectMany,Tree.eval_reindex]
    have he (z : Fin 0 → ℝ) : v ∘ Sum.elim Fin.elim0 id = Sum.elim z v := by
      funext i; cases i with
      | inl i => exact Fin.elim0 i
      | inr i => rfl
    exact ⟨fun h => ⟨Fin.elim0,by rwa [← he]⟩,fun ⟨z,h⟩ => by rwa [he z]⟩
  | succ n ih =>
    rw [projectMany,ih]
    have h (z : Fin n → ℝ) (x : ℝ) :
        push (Sum.elim z v) x ∘ dropVar = Sum.elim (Fin.cons x z : Fin (n+1) → ℝ) v := by
      funext i
      cases i with
      | inl i => cases i using Fin.cases <;> simp [dropVar,push]
      | inr i => rfl
    simp only [eval_project,Tree.eval_reindex,h]
    exact ⟨fun ⟨z,x,hx⟩ => ⟨Fin.cons x z,hx⟩,
      fun ⟨z,hz⟩ => ⟨Fin.tail z,z 0,by rwa [Fin.cons_self_tail]⟩⟩
end Engine

def E.integer (v : σ → ℤ) : E σ → ℤ
  | .int z => z
  | .var i => v i
  | .add a b => integer v a + integer v b
  | .mul a b => integer v a * integer v b
  | .neg a => -integer v a

theorem E.cast_integer (v : σ → ℤ) (p : E σ) :
    (p.integer v : ℝ) = E.eval (fun i => (v i : ℝ)) p := by
  induction p <;> simp_all [integer]

def Tree.run (v : σ → ℤ) : Tree σ α → α
  | .leaf a => a
  | .branch p k => run v (k (SignType.sign (p.integer v)))

theorem Tree.run_eq (v : σ → ℤ) (t : Tree σ α) :
    t.run v = Tree.eval (fun i => (v i : ℝ)) t := by
  induction t with
  | leaf => simp [run]
  | branch p k ih => simp [run,ih,← E.cast_integer,sign_intCast]

end MF25.QE
