module
public import FR11.FanPrism

/-!
# Arbitrarily fine hemisphere chains away from the origin

The chains are built in nested coordinate subspaces with the sup norm.
A straight cone stays inside the unit ball and reduces the lower radius
by at most a factor of three at each step.
-/
@[expose] public section
noncomputable section
namespace FR11.Fan
variable {X : Type} [AddCommGroup X]

def cycle (i : ℕ) (c : Chain X) : Chain X := c - parity i • push Neg.neg c

theorem cycle_cycle (i : ℕ) (c : Chain X) : cycle (i+1) (cycle i c) = 0 := by
  have e : (Neg.neg : X → X) ∘ Neg.neg = id := by funext; simp
  rw [cycle,cycle,map_sub,map_zsmul,push_push,e,push_id,parity_succ,
    neg_smul,smul_sub,smul_smul,parity_sq,one_smul]
  abel

theorem cycle_bd (i : ℕ) (c : Chain X) : bd (cycle i c) = cycle i (bd c) := by
  rw [cycle,cycle,map_sub,map_zsmul,bd_push]

structure Caps (R : X → X → Prop) (m : ℕ) where
  h : ℕ → Chain X
  seed : ∃ x, h 0 = atom [x]
  edge : ∀ i < m, bd (h (i+1)) = cycle i (h i)
  fine : ∀ i ≤ m, Span (Clique R) (h i)

theorem Caps.closed {R : X → X → Prop} {m : ℕ} (A : Caps R m) {i : ℕ} (hi : i ≤ m) :
    bd (cycle i (A.h i)) = 0 := by
  cases i with
  | zero =>
    obtain ⟨x,hx⟩ := A.seed
    simp [cycle,hx]
  | succ i => rw [cycle_bd,A.edge i hi,cycle_cycle]

theorem cycle_span {R : X → X → Prop} (hr : ∀ x y, R x y → R (-x) (-y))
    (i : ℕ) {a : Chain X} (ha : Span (Clique R) a) : Span (Clique R) (cycle i a) := by
  apply ha.sub
  apply Span.mul
  apply ha.mapped
  intro s hs x hx y hy
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hx
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hy
  exact hr _ _ (hs _ hu _ hv)

abbrev Vec (d : ℕ) := Fin d → ℝ
variable {d : ℕ}

def Valid (i : ℕ) (x : Vec d) : Prop :=
  (1/3 : ℝ)^i ≤ ‖x‖ ∧ ‖x‖ ≤ 1 ∧ ∀ j : Fin d, i < j.val → x j = 0

def Near (i : ℕ) (ε : ℝ) (x y : Vec d) : Prop :=
  Valid i x ∧ Valid i y ∧ ‖x-y‖ < ε

theorem valid_axis (k : Fin d) : Valid k.val (Pi.single k 1 : Vec d) := by
  unfold Valid
  rw [Pi.norm_single,norm_one]
  exact ⟨pow_le_one₀ (by norm_num) (by norm_num),le_rfl,fun j h =>
    Pi.single_eq_of_ne (show j ≠ k by intro e; subst j; omega) _⟩

theorem Valid.neg {i : ℕ} {x : Vec d} (hx : Valid i x) : Valid i (-x) := by
  simp only [Valid,norm_neg,Pi.neg_apply,neg_eq_zero]
  exact hx

theorem Valid.mono {i j : ℕ} {x : Vec d} (hx : Valid i x) (h : i ≤ j) : Valid j x :=
  ⟨(pow_le_pow_of_le_one (by norm_num) (by norm_num) h).trans hx.1,hx.2.1,
   fun k hk => hx.2.2 k (by omega)⟩

theorem near_neg (i : ℕ) (ε : ℝ) (x y : Vec d) (h : Near i ε x y) :
    Near i ε (-x) (-y) := by
  exact ⟨h.1.neg,h.2.1.neg,by rw [neg_sub_neg,norm_sub_rev]; exact h.2.2⟩

def mix (b : Vec d) (t : ℝ) (x : Vec d) := (1-t) • x + t • b

theorem mix_valid {i : ℕ} {x : Vec d} (hx : Valid i x) (hi : i+1 < d)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    Valid (i+1) (mix (Pi.single ⟨i+1,hi⟩ 1) t x) := by
  let k : Fin d := ⟨i+1,hi⟩
  let b : Vec d := Pi.single k 1
  change Valid (i+1) (mix b t x)
  have hb : ‖b‖ = 1 := by simp [b,Pi.norm_single]
  have h₁ : t ≤ ‖mix b t x‖ := by
    have h := norm_le_pi_norm (mix b t x) k
    simpa [mix,hx.2.2 k (show i < k.val by exact Nat.lt_succ_self i),b,abs_of_nonneg ht] using h
  have h₂ : (1-t)*‖x‖ ≤ ‖mix b t x‖ + t := by
    have h := norm_le_norm_add_norm_sub (mix b t x) ((1-t) • x)
    simpa [mix,norm_smul,hb,abs_of_nonneg ht,abs_of_nonneg (sub_nonneg.mpr ht')] using h
  refine ⟨?_,?_,?_⟩
  · rw [pow_succ]
    nlinarith [hx.1,mul_le_mul_of_nonneg_left hx.2.1 ht]
  · apply (norm_add_le _ _).trans
    rw [norm_smul,norm_smul,hb,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg ht,
      abs_of_nonneg (sub_nonneg.mpr ht')]
    nlinarith [mul_le_mul_of_nonneg_left hx.2.1 (sub_nonneg.mpr ht')]
  · intro j hj
    have hne : j ≠ k := by intro h; subst j; simp [k] at hj
    simp [mix,b,Pi.single_eq_of_ne hne,hx.2.2 j (by omega)]

theorem mix_close {b x y : Vec d} {ε s t : ℝ} (hb : ‖b‖ ≤ 1) (hy : ‖y‖ ≤ 1)
    (hxy : ‖x-y‖ < ε/2) (hs : 0 ≤ s) (hs' : s ≤ 1) (hst : |s-t| < ε/4) :
    ‖mix b s x - mix b t y‖ < ε := by
  have he : mix b s x - mix b t y = (1-s) • (x-y) + (s-t) • (b-y) := by
    unfold mix
    module
  rw [he]
  apply lt_of_le_of_lt (norm_add_le _ _)
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hs')]
  have hby : ‖b-y‖ ≤ 2 := by linarith [norm_sub_le b y]
  nlinarith [mul_le_mul_of_nonneg_left hby (abs_nonneg (s-t)),
    mul_nonneg hs (norm_nonneg (x-y))]

theorem fill_near {i : ℕ} (hi : i+1 < d) {a : Chain (Vec d)}
    {ε : ℝ} (hε : 0 < ε) (ha : Span (Clique (Near i (ε/2))) a) (hz : bd a = 0) :
    ∃ c : Chain (Vec d), Span (Clique (Near (i+1) ε)) c ∧ bd c = a := by
  obtain ⟨m,hm⟩ := exists_nat_one_div_lt (show 0 < ε/4 by positivity)
  let b : Vec d := Pi.single ⟨i+1,hi⟩ 1
  have hb : Valid (i+1) b := valid_axis ⟨i+1,hi⟩
  let t : ℕ → ℝ := fun k => k / ((m:ℝ)+1)
  let f : ℕ → Vec d → Vec d := fun k => mix b (t k)
  have h₀ : f 0 = id := by funext; simp [f,t,mix]
  have hN : f (m+1) = fun _ => b := by
    funext
    simp [f,t,mix,div_self (show (m:ℝ)+1 ≠ 0 by positivity)]
  apply fill ha hz _ f (m+1) b h₀ hN ⟨hb,hb,by simpa using hε⟩
  intro k hk x y hxy u v hu hv
  have hto (j : ℕ) (hj : j = k ∨ j = k+1) :
      0 ≤ t j ∧ t j ≤ 1 ∧ t k ≤ t j ∧ t j ≤ t (k+1) := by
    have hden : 0 < (m:ℝ)+1 := by positivity
    unfold t
    refine ⟨by positivity, ?_, ?_, ?_⟩
    · rw [div_le_iff₀ hden,one_mul]; exact_mod_cast (show j ≤ m+1 by omega)
    · gcongr; omega
    · gcongr; omega
  have ht (j l : ℕ) (hj : j = k ∨ j = k+1) (hl : l = k ∨ l = k+1) :
      Near (i+1) ε (f j x) (f l y) := by
    obtain ⟨h₁,h₂,h₃,h₄⟩ := hto j hj
    obtain ⟨h₅,h₆,h₇,h₈⟩ := hto l hl
    refine ⟨mix_valid hxy.1 hi h₁ h₂,mix_valid hxy.2.1 hi h₅ h₆,
      mix_close hb.2.1 hxy.2.1.2.1 hxy.2.2 h₁ h₂ ?_⟩
    have he : t (k+1) - t k = 1 / ((m:ℝ)+1) := by
      simp [t,← sub_div]
    exact abs_lt.mpr ⟨by linarith,by linarith⟩
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;>
    apply ht <;> simp

theorem caps {m : ℕ} (h : m < d) {ε : ℝ} (hε : 0 < ε) :
    Nonempty (Caps (Near (d := d) m ε) m) := by
  induction m generalizing ε with
  | zero =>
    let x : Vec d := Pi.single ⟨0,h⟩ 1
    have hx : Valid 0 x := valid_axis ⟨0,h⟩
    refine ⟨fun _ => atom [x],⟨x,rfl⟩,by intros; omega,?_⟩
    intro i _
    apply Span.one
    simp only [Clique,List.mem_singleton,forall_eq]
    exact ⟨hx,hx,by simpa using hε⟩
  | succ m ih =>
    obtain ⟨A⟩ := ih (by omega) (show 0 < ε/2 by positivity)
    obtain ⟨c,hc,he⟩ := fill_near h hε
      (cycle_span (near_neg _ _) m (A.fine m le_rfl)) (A.closed le_rfl)
    refine ⟨fun i => if i ≤ m then A.h i else c,?_,?_,?_⟩
    · simpa using A.seed
    · intro i hi
      by_cases hi' : i < m
      · simpa [show i+1 ≤ m by omega,show i ≤ m by omega] using A.edge i hi'
      · have : i = m := by omega
        subst i
        simpa using he
    · intro i hi
      by_cases hi' : i ≤ m
      · rw [ite_eq_left hi']
        exact (A.fine i hi').mono fun s hs x hx y hy =>
          let e := hs x hx y hy
          ⟨e.1.mono (by omega),e.2.1.mono (by omega),by linarith [e.2.2]⟩
      · simpa [hi'] using hc

end FR11.Fan
