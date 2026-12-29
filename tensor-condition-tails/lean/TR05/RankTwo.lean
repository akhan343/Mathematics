import TR05.Cubic

/-! Rank two in arbitrary order and dimensions. Coordinates with at most
three moved factors suffice to recover the whole first jet at the collision. -/
noncomputable section
set_option autoImplicit false
open NLA.Statements.TR06 TR05.Cubic
namespace TR05.RankTwo

private theorem parity_perm {ι : Type} {l r : List ι} (h : l.Perm r) (a b : ι → ℝ) (s : ℝ) :
    parity a b s l = parity a b s r := by
  induction h with
  | nil => rfl
  | cons x h ih => rw [parity,parity,ih]
  | swap x y l => simp only [parity]; ext <;> ring
  | trans _ _ h₁ h₂ => exact h₁.trans h₂

private theorem parity_restrict {ι : Type} [DecidableEq ι] [Fintype ι] (l : List ι)
    (hl : l.Nodup) (a b : ι → ℝ) (s : ℝ) :
    parity (fun i => if i ∈ l then a i else 1) (fun i => if i ∈ l then b i else 0)
      s Finset.univ.toList = parity a b s l := by
  let r := (Finset.univ \ l.toFinset).toList
  have hr (i : ι) : i ∈ r ↔ i ∉ l := by simp [r]
  have hd : l.Disjoint r := fun i hi h => (hr i).mp h hi
  have hp : Finset.univ.toList.Perm (l ++ r) := by
    apply (List.perm_ext_iff_of_nodup (Finset.nodup_toList Finset.univ)
      (List.nodup_append.mpr ⟨hl,show r.Nodup from Finset.nodup_toList _,
        fun i hi j hj e => hd hi (e.symm ▸ hj)⟩)).mpr
    intro i
    simp [hr,Classical.em]
  rw [parity_perm hp]
  have he (m : List ι) (hm : ∀ i ∈ m, i ∉ l) :
      parity (fun i => if i ∈ l then a i else 1) (fun i => if i ∈ l then b i else 0)
        s m = (1,0) := by
    induction m with
    | nil => rfl
    | cons i m ih => simp [parity,hm i (by simp),ih (fun j hj => hm j (by simp [hj]))]
  have hh (m : List ι) (hm : ∀ i ∈ m, i ∈ l) :
      parity (fun i => if i ∈ l then a i else 1) (fun i => if i ∈ l then b i else 0)
        s (m ++ r) = parity a b s m := by
    induction m with
    | nil => exact he r (fun i => (hr i).mp)
    | cons i m ih => simp only [List.cons_append,parity,ite_eq_left (hm i (by simp)),
        ih (fun j hj => hm j (by simp [hj]))]
  exact hh _ (fun _ => id)

variable {d : ℕ} {n : Fin d → ℕ}

abbrev Param (q : Entry n) := EuclideanSpace ℝ (Option (Bool × NLA.TR06.PivotIndex q))

def data (q : Entry n) (j₀ : Fin d) : Data n 0 (Param q) where
  anchor := j₀
  q := q
  x y j i := if h : i = q j then 1 else y (some (false,⟨j,⟨i,h⟩⟩))
  v y j i := if h : i = q j then 0 else 1 + y (some (true,⟨j,⟨i,h⟩⟩))
  a y := y none
  other := Fin.elim0
  hx _ _ := by simp
  hv _ _ := by simp
  sx _ _ := by split_ifs <;> fun_prop
  sv _ _ := by split_ifs <;> fun_prop
  sa := contDiff_piLp_apply 2
  so := fun l => Fin.elim0 l

variable (q : Entry n) (j₀ : Fin d)
variable (w : ℝ × Param q) (u : ∀ i, {j : Fin (n i) // j ≠ q i})

def idx (l : List (Fin d)) : Entry n := fun i => if i ∈ l then (u i).1 else q i
private def X (i : Fin d) := w.2 (some (false,⟨i,u i⟩))
private def V (i : Fin d) := w.2 (some (true,⟨i,u i⟩))

private def along (t : ℝ) (l : List (Fin d)) : ℝ × ℝ :=
  parity (fun i => t*X q w u i) (fun i => 1+t*V q w u i) (t*w.1) l

private theorem entry_line (l : List (Fin d)) (hl : l.Nodup) (t : ℝ) :
    (data q j₀).chart (t • w) (idx q u l) =
      2*(along q w u t l).2 + 2*(t*w.2 none)*(along q w u t l).1 := by
  have ha : (fun i => (data q j₀).x (t • w.2) i (idx q u l i)) =
      (fun i => if i ∈ l then t*X q w u i else 1) := by
    funext i
    by_cases h : i ∈ l <;> simp [idx,h,data,(u i).2,X]
  have hb : (fun i => (data q j₀).v (t • w.2) i (idx q u l i)) =
      (fun i => if i ∈ l then 1+t*V q w u i else 0) := by
    funext i
    by_cases h : i ∈ l <;> simp [idx,h,data,(u i).2,V]
  simp only [Data.chart, PiLp.toLp_apply, coeff, Prod.smul_fst, Prod.smul_snd, ha, hb,
    parity_restrict l hl, Fintype.sum_empty, add_zero]
  rfl

/-- The first derivative of each of the two polynomial parts at the collision. -/
private def jet : List (Fin d) → ℝ × ℝ
  | [] => (0,0)
  | i::l => let z := along q w u 0 l
            (X q w u i*z.1 + w.1*z.2,
             V q w u i*z.1 + (jet l).1 + X q w u i*z.2)

private theorem jet_spec (l : List (Fin d)) :
    HasDerivAt (fun t => (along q w u t l).1) (jet q w u l).1 0 ∧
    HasDerivAt (fun t => (along q w u t l).2) (jet q w u l).2 0 := by
  induction l with
  | nil => exact ⟨hasDerivAt_const _ _,hasDerivAt_const _ _⟩
  | cons i l ih =>
    have hx := (hasDerivAt_id' (0 : ℝ)).mul_const (X q w u i)
    have hv := ((hasDerivAt_id' (0 : ℝ)).mul_const (V q w u i)).const_add 1
    have hs := (hasDerivAt_id' (0 : ℝ)).mul_const w.1
    constructor
    · simpa only [along,parity,jet,zero_mul,zero_add,add_zero,one_mul,mul_one] using
        (hx.fun_mul ih.1).fun_add ((hs.fun_mul hv).fun_mul ih.2)
    · simpa only [along,parity,jet,zero_mul,zero_add,add_zero,one_mul,mul_one] using
        (hv.fun_mul ih.1).fun_add (hx.fun_mul ih.2)

/-- Vanishing on entries in at most three moved coordinates suffices. -/
def LowZero (z : Tensor n ℝ) : Prop :=
  ∀ (u : ∀ i, {j : Fin (n i) // j ≠ q i}) (l : List (Fin d)), l.Nodup → l.length ≤ 3 →
    z (idx q u l) = 0

private theorem jet_zero_at (l : List (Fin d)) (hl : l.Nodup)
    (hw : (fderiv ℝ (data q j₀).chart (0,0) w) (idx q u l) = 0) :
    2*(jet q w u l).2 + 2*w.2 none*(along q w u 0 l).1 = 0 := by
  have hl' : HasDerivAt (fun t : ℝ => t • w) w 0 := by
    simpa using (hasDerivAt_id' (0 : ℝ)).smul_const w
  have hc := ((data q j₀).smooth.differentiable one_ne_zero ((0 : ℝ) • w)).hasFDerivAt
  have he := (EuclideanSpace.proj (𝕜 := ℝ) (idx q u l)).hasFDerivAt.comp_hasDerivAt 0
    (hc.comp_hasDerivAt 0 hl')
  rw [zero_smul] at he
  have hz : HasDerivAt (fun t : ℝ => (data q j₀).chart (t • w) (idx q u l)) 0 0 := by
    change HasDerivAt (fun t : ℝ => (data q j₀).chart (t • w) (idx q u l))
      ((fderiv ℝ (data q j₀).chart (0,0) w) (idx q u l)) 0 at he
    rw [hw] at he
    exact he
  have h := jet_spec q w u l
  have ha := (hasDerivAt_id' (0 : ℝ)).mul_const (w.2 none)
  have hd := (h.2.const_mul 2).fun_add ((ha.const_mul 2).fun_mul h.1)
  simp_rw [entry_line q j₀ w u l hl] at hz
  simpa using hd.unique hz


private theorem jet_zero (hw : LowZero q (fderiv ℝ (data q j₀).chart (0,0) w))
    (l : List (Fin d)) (hl : l.Nodup) (hs : l.length ≤ 3) :
    2*(jet q w u l).2 + 2*w.2 none*(along q w u 0 l).1 = 0 :=
  jet_zero_at q j₀ w u l hl (hw u l hl hs)

/-- Only one triple and a set of edges containing a triangle with all
vertices attached to it are needed. The same derivative estimate then
applies to configurations where many low entries are unavailable. -/
theorem detector (a b e : Fin d) (hab : a ≠ b) (hae : a ≠ e) (hbe : b ≠ e)
    (z : ℝ × Param q)
    (hz : let L := fderiv ℝ (data q j₀).chart (0,0) z
          L q = 0 ∧
          L (idx q u [a,b,e]) = 0 ∧
          (∀ i t, L (idx q (Function.update u i t) [i]) = 0) ∧
          (∀ i t j, i ≠ j → (j = a ∨ j = b) →
            L (idx q (Function.update u i t) [i,j]) = 0)) : z = 0 := by
  rcases hz with ⟨h₀,h₃,h₁,h₂⟩
  have hq : z.2 none = 0 := by
    have h := jet_zero_at q j₀ z u [] (by simp) (by rw [show idx q u [] = q by funext i; simp [idx]]; exact h₀)
    simpa [jet,along,parity] using h
  have hs : z.1 = 0 := by
    have h := jet_zero_at q j₀ z u [a,b,e] (by simp [hab,hae,hbe]) h₃
    simpa [jet,along,parity] using h
  have hp (i : Fin d) (t : {j : Fin (n i) // j ≠ q i}) (j : Fin d)
      (hij : i ≠ j) (hj : j = a ∨ j = b) :
      z.2 (some (false,⟨i,t⟩)) + X q z u j = 0 := by
    have h := jet_zero_at q j₀ z (Function.update u i t) [i,j] (by simp [hij])
      (h₂ i t j hij hj)
    simp [jet,along,parity,X,Function.update_of_ne hij.symm] at h
    unfold X
    linarith
  have ha : X q z u a = 0 := by
    have hab' : X q z u a + X q z u b = 0 := hp a (u a) b hab (.inr rfl)
    have hea' : X q z u e + X q z u a = 0 := hp e (u e) a hae.symm (.inl rfl)
    have heb' : X q z u e + X q z u b = 0 := hp e (u e) b hbe.symm (.inr rfl)
    linarith
  have hb : X q z u b = 0 := by
    have h : X q z u a + X q z u b = 0 := hp a (u a) b hab (.inr rfl)
    rw [ha,zero_add] at h
    exact h
  refine Prod.ext hs ?_
  apply PiLp.ext
  rintro (_|⟨c,i,t⟩)
  · exact hq
  cases c
  · by_cases h : i = a
    · have hx := hp i t b (by exact h.symm ▸ hab) (.inr rfl)
      rw [hb,add_zero] at hx
      exact hx
    · have hx := hp i t a h (.inl rfl)
      rw [ha,add_zero] at hx
      exact hx
  · have h := jet_zero_at q j₀ z (Function.update u i t) [i] (by simp) (h₁ i t)
    simpa [jet,along,parity,V] using h

private theorem recover (hd : 3 ≤ d)
    (hw : LowZero q (fderiv ℝ (data q j₀).chart (0,0) w)) :
    w.1 = 0 ∧ w.2 none = 0 ∧ ∀ i, X q w u i = 0 ∧ V q w u i = 0 := by
  let a : Fin d := ⟨0, by omega⟩
  let b : Fin d := ⟨1, by omega⟩
  let c : Fin d := ⟨2, by omega⟩
  have hab : a ≠ b := by simp [a,b]
  have hac : a ≠ c := by simp [a,c]
  have hbc : b ≠ c := by simp [b,c]
  have hp (i j : Fin d) (hij : i ≠ j) : X q w u i + X q w u j = 0 := by
    have h := jet_zero q j₀ w u hw [i,j] (by simp [hij]) (by simp)
    simp [jet,along,parity] at h
    linarith
  have h₀ : X q w u a = 0 := by linarith [hp a b hab,hp a c hac,hp b c hbc]
  refine ⟨?_,?_,fun i => ⟨?_,?_⟩⟩
  · have h := jet_zero q j₀ w u hw [a,b,c] (by simp [hab,hac,hbc]) (by simp)
    simp [jet,along,parity] at h
    exact h
  · have h := jet_zero q j₀ w u hw [] (by simp) (by simp)
    simpa [jet,along,parity] using h
  · by_cases hi : i = a
    · exact hi.symm ▸ h₀
    · linarith [hp i a hi]
  · have h := jet_zero q j₀ w u hw [i] (by simp) (by simp)
    simpa [jet,along,parity] using h

theorem low_zero_imp (hd : 3 ≤ d) (hn : ∀ j, 2 ≤ n j)
    (z : ℝ × Param q) (hz : LowZero q (fderiv ℝ (data q j₀).chart (0,0) z)) : z = 0 := by
  have hex (i : Fin d) : ∃ j : Fin (n i), j ≠ q i := by
    have hi := hn i
    by_cases hz : (q i).val = 0
    · exact ⟨⟨1,by omega⟩,by intro he; have := congrArg Fin.val he; simp [hz] at this⟩
    · exact ⟨⟨0,by omega⟩,by intro he; exact hz (congrArg Fin.val he.symm)⟩
  let v : ∀ i, {j : Fin (n i) // j ≠ q i} :=
    fun i => ⟨(hex i).choose,(hex i).choose_spec⟩
  have hx := recover q j₀ z v hd hz
  refine Prod.ext hx.1 ?_
  apply PiLp.ext
  rintro (_|⟨c,i,j⟩)
  · exact hx.2.1
  · have hu := (recover q j₀ z (Function.update v i j) hd hz).2.2 i
    unfold X V at hu
    rw [Function.update_self] at hu
    cases c
    · exact hu.1
    · exact hu.2

theorem injective (hd : 3 ≤ d) (hn : ∀ j, 2 ≤ n j) :
    Function.Injective (fderiv ℝ (data q j₀).chart (0,0)) := by
  intro x y h
  apply sub_eq_zero.mp
  apply low_zero_imp q j₀ hd hn
  rw [map_sub,h,sub_self]
  exact fun _ _ _ _ => rfl

theorem poleChart (hd : 3 ≤ d) (hn : ∀ j, 2 ≤ n j) :
    PoleChart (data q j₀).chart 2 0 := by
  apply (data q j₀).poleChart _ _ (injective q j₀ hd hn) (fun i => Fin.elim0 i)
  simp only [Param, Module.finrank_prod, Module.finrank_self, finrank_euclideanSpace,
    Fintype.card_option, Fintype.card_prod, Fintype.card_bool,
    NLA.TR06.card_pivotIndex,ManifoldDimension]
  omega

end TR05.RankTwo
