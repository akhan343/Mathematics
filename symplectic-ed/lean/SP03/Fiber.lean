module
public import SP03.Generic

/-! Thresholds for cardinalities of the entire complex fiber. -/
@[expose] public section
noncomputable section
namespace SP03
open MvPolynomial

variable {σ τ : Type}

abbrev Family (σ τ : Type) := τ → MvPolynomial (σ ⊕ τ) ℂ
def runFamily (F : Family σ τ) (u : σ → ℂ) (x : τ → ℂ) (i : τ) : ℂ :=
  eval (Sum.elim u x) (F i)

def Many {A B : Type} [Zero B] (f : A → B) (n : ℕ) :=
  ∃ x : Fin n → A, Function.Injective x ∧ ∀ i, f (x i) = 0

abbrev Aux (τ : Type) (n : ℕ) := (Fin n × τ) ⊕ (Fin n × Fin n × τ)

def copyVar (σ τ : Type) {n : ℕ} (i : Fin n) : σ ⊕ τ → σ ⊕ Aux τ n :=
  Sum.elim Sum.inl fun t => Sum.inr (Sum.inl (i,t))

def sep [Fintype τ] {n : ℕ} (i j : Fin n) : MvPolynomial (σ ⊕ Aux τ n) ℂ :=
  (∑ k : τ, X (Sum.inr (Sum.inr (i,j,k))) *
    (X (Sum.inr (Sum.inl (i,k))) - X (Sum.inr (Sum.inl (j,k))))) - 1

def conditions [Fintype τ] (F : Family σ τ) (n : ℕ) :
    Set (MvPolynomial (σ ⊕ Aux τ n) ℂ) :=
  {p | (∃ (i : Fin n) (k : τ), p = rename (copyVar σ τ i) (F k)) ∨
       (∃ i j : Fin n, i ≠ j ∧ p = sep i j)}

theorem encode_many [Fintype τ] (F : Family σ τ) (n : ℕ) (u : σ → ℂ) :
    Many (runFamily F u) n ↔
    ∃ y : Aux τ n → ℂ, ∀ p ∈ conditions F n, eval (Sum.elim u y) p = 0 := by
  classical
  have copy (y : Aux τ n → ℂ) (i : Fin n) (k : τ) :
      eval (Sum.elim u y) (rename (copyVar σ τ i) (F k)) =
      runFamily F u (fun t => y (Sum.inl (i,t))) k := by
    rw [eval_rename, runFamily]
    congr 2
    funext a
    cases a <;> rfl
  have diff (y : Aux τ n → ℂ) (i j : Fin n) :
      eval (Sum.elim u y) (sep i j) = 0 ↔
        (∑ k : τ, y (Sum.inr (i,j,k)) * (y (.inl (i,k)) - y (.inl (j,k)))) = 1 := by
    simp [sep,sub_eq_zero]
  constructor
  · rintro ⟨x,hx,he⟩
    have coeff (i j : Fin n) : ∃ c : τ → ℂ, i ≠ j →
        ∑ k, c k * (x i k - x j k) = 1 := by
      by_cases h : i = j
      · exact ⟨0,fun t => (t h).elim⟩
      obtain ⟨k,hk⟩ := Function.ne_iff.mp (hx.ne h)
      refine ⟨fun l => if l=k then (x i k-x j k)⁻¹ else 0, fun _ => ?_⟩
      simp [ite_mul,inv_mul_cancel₀ (sub_ne_zero.mpr hk)]
    choose c hc using coeff
    let y : Aux τ n → ℂ := Sum.elim (fun s => x s.1 s.2) (fun a => c a.1 a.2.1 a.2.2)
    refine ⟨y,?_⟩
    rintro p (⟨i,k,rfl⟩|⟨i,j,h,rfl⟩)
    · rw [copy]
      exact congrFun (he i) k
    · exact (diff y i j).mpr (hc i j h)
  · rintro ⟨y,h⟩
    let x : Fin n → τ → ℂ := fun i k => y (.inl (i,k))
    refine ⟨x,?_,?_⟩
    · intro i j e
      by_contra ne
      have a := (diff y i j).mp (h _ (.inr ⟨i,j,ne,rfl⟩))
      change (∑ k, y (.inr (i,j,k)) * (x i k - x j k)) = 1 at a
      simp [e] at a
    · intro i
      funext k
      exact (copy y i k).symm.trans (h _ (.inl ⟨i,k,rfl⟩))

theorem threshold [Finite σ] [Fintype τ] (F : Family σ τ) (n : ℕ) :
    OnOpen fun u => Many (runFamily F u) n ↔
      originPrime σ ∈ projection (conditions F n) :=
  (generic_projection _).mono fun u h => (encode_many F n u).trans h

theorem count_of_two_thresholds {A B : Type} [Zero B] {f : A → B} {n : ℕ}
    (h : Many f n) (k : ¬ Many f (n+1)) :
    Nonempty ({x // f x = 0} ≃ Fin n) := by
  classical
  obtain ⟨x,hx,e⟩ := h
  let y : Fin n → {x // f x = 0} := fun i => ⟨x i,e i⟩
  have inj : Function.Injective y := fun _ _ he => hx (congrArg Subtype.val he)
  have sur : Function.Surjective y := by
    intro z
    by_contra hz
    apply k
    let a : Fin (n+1) → {x // f x = 0} := Fin.cons (α:=fun _ => {x // f x = 0}) z y
    have ai : Function.Injective a := by
      intro i j h
      cases i using Fin.cases <;> cases j using Fin.cases <;> simp [a,inj.eq_iff] at *
      · exact (hz _ h.symm).elim
      · exact (hz _ h).elim
      · exact h
    exact ⟨fun i => (a i).val,Subtype.val_injective.comp ai,fun i => (a i).property⟩
  exact ⟨(Equiv.ofBijective y ⟨inj,sur⟩).symm⟩

theorem family_generic [Finite σ] [Fintype τ] (F : Family σ τ) (b : ℕ)
    (bound : ¬ OnOpen fun u => Many (runFamily F u) (b+1)) :
    ∃ d ≤ b, OnOpen fun u => Nonempty ({x // runFamily F u x = 0} ≃ Fin d) := by
  classical
  let P (n : ℕ) := originPrime σ ∈ projection (conditions F n)
  have pos : P 0 := by
    obtain ⟨u,h⟩ := (threshold F 0).exists
    exact h.mp ⟨Fin.elim0,Function.injective_of_subsingleton _,fun i => i.elim0⟩
  have neg : ¬ P (b+1) := fun h => bound ((threshold F _).mono fun _ e => e.mpr h)
  let d := Nat.findGreatest P b
  have hd : P d := Nat.findGreatest_spec (Nat.zero_le _) pos
  have le : d ≤ b := Nat.findGreatest_le _
  have nx : ¬ P (d+1) := by
    intro h
    rcases le.eq_or_lt with deq | lt
    · exact neg (by rwa [deq] at h)
    · exact Nat.not_succ_le_self d (Nat.le_findGreatest lt h)
  exact ⟨d,le,((threshold F d).and (threshold F (d+1))).mono fun _ e =>
    count_of_two_thresholds (e.1.mpr hd) (fun k => nx (e.2.mp k))⟩
end SP03
end
