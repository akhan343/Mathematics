module
public import FR11.HopfGap

/-!
# Algebraic independence by one-coordinate interpolation

A polynomial relation at the limiting list holds on every late rational
truncation. During a long stretch where only a single coordinate changes,
the resulting univariate polynomial has more roots than its degree.
Taking the limit and iterating integer translations gives the contradiction.
-/

@[expose] public section
noncomputable section
namespace FR11.Hopf.Digits
open Filter Topology MvPolynomial

variable {N : ℕ}

theorem line_polynomial (p : MvPolynomial (Fin N) ℚ) (i : Fin N) :
    ∃ d : ℕ, ∀ x : Fin N → ℝ, ∃ q : Polynomial ℝ, q.natDegree ≤ d ∧
      ∀ t, q.eval t = aeval (Function.update x i t) p := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    refine ⟨0,fun x => ⟨Polynomial.C (algebraMap ℚ ℝ a),by simp,?_⟩⟩
    intro t
    rw [Polynomial.eval_C,aeval_C]
  | add p q hp hq =>
    obtain ⟨d,hp⟩ := hp
    obtain ⟨e,hq⟩ := hq
    refine ⟨max d e,?_⟩
    intro x
    obtain ⟨P,hP,he⟩ := hp x
    obtain ⟨Q,hQ,hf⟩ := hq x
    exact ⟨P+Q,(Polynomial.natDegree_add_le _ _).trans (max_le_max hP hQ),
      fun t => by rw [Polynomial.eval_add,he,hf,map_add]⟩
  | mul_X p j hp =>
    obtain ⟨d,hp⟩ := hp
    refine ⟨d+1,?_⟩
    intro x
    obtain ⟨P,hP,he⟩ := hp x
    by_cases hij : j = i
    · subst j
      refine ⟨P*Polynomial.X,Polynomial.natDegree_mul_le.trans (by simp [hP]),?_⟩
      intro t
      rw [Polynomial.eval_mul,he,Polynomial.eval_X,map_mul,aeval_X,Function.update_self]
    · refine ⟨P*Polynomial.C (x j),Polynomial.natDegree_mul_le.trans ?_,?_⟩
      · rw [Polynomial.natDegree_C]
        omega
      intro t
      rw [Polynomial.eval_mul,he,Polynomial.eval_C,map_mul,aeval_X,Function.update_of_ne hij]

theorem approx_step (b : Fin N → ℤ) (m : ℕ) (i : Fin N) :
    approx b (m+1) i = approx b m i + digit i m := by
  simp only [approx,trunc,Finset.sum_range_succ]
  ring

private theorem stretch (i : Fin N) (d L : ℕ) :
    ∃ m, L ≤ m ∧ ∀ s, s ≤ d → (m+s).sqrt % N = i.val := by
  let a := N*(L+d)+i.val
  have hN : 0 < N := i.pos
  have hd : L+d ≤ a := (Nat.le_mul_of_pos_left _ hN).trans (Nat.le_add_right _ _)
  refine ⟨a*a, (show L ≤ a from by omega).trans (Nat.le_mul_self _),?_⟩
  intro s hs
  have he : (a*a+s).sqrt = a := by
    have h₁ := Nat.le_sqrt.mpr (Nat.le_add_right (a*a) s)
    have h₂ : (a*a+s).sqrt < a+1 := Nat.sqrt_lt.mpr (by nlinarith)
    omega
  rw [he,Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt i.isLt]

theorem stretch_values (b : Fin N → ℤ) (i : Fin N) (d L : ℕ) :
    ∃ m, L ≤ m ∧ ∃ f : Fin (d+1) → ℝ, Function.Injective f ∧
      ∀ j, Function.update (approx b m) i (f j) = approx b (m+j.val) := by
  obtain ⟨m,hm,hstep⟩ := stretch i d L
  let f : Fin (d+1) → ℝ := fun j => approx b (m+j.val) i
  have hmono : StrictMono f := by
    rw [Fin.strictMono_iff_lt_succ]
    intro j
    change approx b (m+j.val) i < approx b (m+(j.val+1)) i
    rw [← Nat.add_assoc,approx_step]
    have hv : 0 < digit i (m+j.val) := by
      rw [digit,ite_eq_left (hstep _ j.isLt.le)]
      exact one_div_pos.mpr (den_pos _)
    exact lt_add_of_pos_right _ hv
  refine ⟨m,hm,f,hmono.injective,?_⟩
  intro j
  funext l
  by_cases he : l = i
  · subst l; rw [Function.update_self]
  rw [Function.update_of_ne he]
  have h' (s : ℕ) (hs : s ≤ d) : approx b m l = approx b (m+s) l := by
    induction s with
    | zero => rfl
    | succ s ih =>
      have hh : (m+s).sqrt % N ≠ l.val := by
        rw [hstep s (by omega)]
        exact fun h => he (Fin.ext h.symm)
      rw [← Nat.add_assoc,approx_step,digit,ite_eq_right hh,add_zero,← ih (by omega)]
  exact h' j.val (by omega)

theorem continuous_aeval (p : MvPolynomial (Fin N) ℚ) :
    Continuous (fun x : Fin N → ℝ => aeval x p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp only [aeval_C]; exact continuous_const
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p j hp => simp only [map_mul,aeval_X]; exact hp.mul (continuous_apply _)

theorem coordinate_line (p : MvPolynomial (Fin N) ℚ) (b : Fin N → ℤ)
    (h : aeval (point b) p = 0) (i : Fin N) (t : ℝ) :
    aeval (Function.update (point b) i t) p = 0 := by
  by_contra he
  have hlim : Tendsto (fun m => Function.update (approx b m) i t) atTop
      (𝓝 (Function.update (point b) i t)) :=
    (continuous_update i).continuousAt.tendsto.comp ((approx_tendsto b).prodMk_nhds tendsto_const_nhds)
  have hn : ∀ᶠ m in atTop, aeval (Function.update (approx b m) i t) p ≠ 0 :=
    ((continuous_aeval p).continuousAt.tendsto.comp hlim).eventually_ne he
  obtain ⟨L,hL⟩ := eventually_atTop.mp ((relation b p h).and hn)
  obtain ⟨d,hd⟩ := line_polynomial p i
  obtain ⟨m,hm,f,hf,hval⟩ := stretch_values b i d L
  obtain ⟨P,hP,hp⟩ := hd (approx b m)
  have hzero : P = 0 := by
    apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero P hf
    · intro j
      rw [hp,hval]
      exact (hL _ (hm.trans (Nat.le_add_right m j.val))).1
    rw [Fintype.card_fin]
    omega
  apply (hL m hm).2
  rw [← hp,hzero,Polynomial.eval_zero]

theorem all_shifts (p : MvPolynomial (Fin N) ℚ) (a : Fin N → ℤ)
    (h : aeval (point a) p = 0) (b : Fin N → ℤ) :
    aeval (point b) p = 0 := by
  have aux (s : Finset (Fin N)) : aeval (point (fun i => if i ∈ s then b i else a i)) p = 0 := by
    induction s using Finset.induction_on with
    | empty => simpa using h
    | insert i s _ ih =>
      have he : point (fun j => if j ∈ insert i s then b j else a j) =
          Function.update (point (fun j => if j ∈ s then b j else a j)) i (value i + b i) := by
        funext j
        by_cases hji : j = i
        · subst j; simp [point]
        · simp [point,hji]
      rw [he]
      exact coordinate_line p _ ih _ _
  simpa using aux Finset.univ

theorem independent_point (a : Fin N → ℤ) : AlgebraicIndependent ℚ (point a) := by
  rw [algebraicIndependent_iff]
  intro p h
  apply MvPolynomial.map_injective (algebraMap ℚ ℝ) (algebraMap ℚ ℝ).injective
  rw [map_zero]
  apply MvPolynomial.funext_set (fun i => Set.range (fun t : ℤ => value i + (t : ℝ)))
  · intro i
    apply Set.infinite_range_of_injective
    intro a b he
    exact Int.cast_injective (add_left_cancel he)
  intro x hx
  choose b hb using (fun i => hx i (Set.mem_univ _))
  have he : x = point b := by funext i; exact (hb i).symm
  rw [he,map_zero,eval_map]
  exact all_shifts p a h b

theorem independent (N : ℕ) : AlgebraicIndependent ℚ (value : Fin N → ℝ) := by
  rw [show (value : Fin N → ℝ) = point (fun _ => 0) by funext i; simp [point]]
  exact independent_point _

#print axioms independent_point

#print axioms independent

end FR11.Hopf.Digits
