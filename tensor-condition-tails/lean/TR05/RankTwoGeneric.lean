import TR05.Cube

/-! Rank-two generic complex identifiability in all tensor formats.

We take slices in a single mode and use two 2×2 minors to exhibit
a principal open set. The scalar ratios of the first two summand
slices are roots of a quadratic. After ordering those roots, the
pencil recovers both summands on the entire first slice. The two
recovered arrays are linearly independent, so every remaining
slice splits uniquely as well. -/

noncomputable section
set_option autoImplicit false

open NLA.Statements.TR06
open Function (update)
namespace TR05
namespace RankTwo

variable {d : ℕ} {n : Fin d → ℕ}

abbrev CT (n : Fin d → ℕ) := Tensor n ℂ
abbrev ArraySpace (n : Fin d → ℕ) := Entry n → ℂ

/-- The two modes for slicing and taking a minor, and two opposite entries. -/
structure Frame (n : Fin d → ℕ) where
  i : Fin d
  j : Fin d
  x : Entry n
  y : Entry n

namespace Frame

variable (R : Frame n)

def slice (k : Fin (n R.i)) (A : CT n) : ArraySpace n :=
  fun q => A (update q R.i k)

def det (X : ArraySpace n) : ℂ :=
  X R.x * X R.y -
    X (update R.x R.j (R.y R.j)) * X (update R.y R.j (R.x R.j))

def first (A : CT n) : ArraySpace n := R.slice (R.x R.i) A

def second (A : CT n) : ArraySpace n := R.slice (R.y R.i) A

def minor (A : CT n) : ℂ :=
  R.first A R.x * R.second A R.y - R.second A R.x * R.first A R.y

def polynomial : MvPolynomial (Entry n) ℂ :=
  let w := fun k : Fin (n R.i) => fun q : Entry n =>
    MvPolynomial.X (R := ℂ) (update q R.i k)
  let a := w (R.x R.i)
  let b := w (R.y R.i)
  (a R.x * a R.y - a (update R.x R.j (R.y R.j)) * a (update R.y R.j (R.x R.j))) *
    (a R.x * b R.y - b R.x * a R.y)

theorem eval_polynomial (A : CT n) :
    MvPolynomial.eval (fun q => A q) R.polynomial = R.det (R.first A) * R.minor A := by
  simp [polynomial, det, minor, first, second, slice]

private theorem slice_add (k : Fin (n R.i)) (X Y : CT n) :
    R.slice k (X + Y) = R.slice k X + R.slice k Y := rfl

private theorem first_add (X Y : CT n) :
    R.first (X + Y) = R.first X + R.first Y := rfl

private theorem second_add (X Y : CT n) :
    R.second (X + Y) = R.second X + R.second Y := rfl

private theorem det_zero : R.det 0 = 0 := by simp [det]

private theorem rankOne_det {X : CT n} (hx : RankOne X) : R.det (R.first X) = 0 := by
  obtain ⟨_,f,rfl⟩ := hx
  simp only [det,first,slice,Outer,PiLp.toLp_apply]
  apply sub_eq_zero.mpr
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro l _
  by_cases h : l = R.i
  · subst l
    simp only [Function.update_self]
  · simp only [Function.update_of_ne h]
    by_cases h' : l = R.j
    · subst l
      simp only [Function.update_self, mul_comm]
    · simp only [Function.update_of_ne h']

private theorem slice_entry (f : (j : Fin d) → Fin (n j) → ℂ)
    (k : Fin (n R.i)) (q : Entry n) :
    R.slice k (Outer f) q = f R.i k *
      ∏ j ∈ Finset.univ.erase R.i, f j (q j) := by
  simp only [slice, Outer, PiLp.toLp_apply]
  rw [← Finset.mul_prod_erase Finset.univ
    (fun j => f j (update q R.i k j)) (Finset.mem_univ R.i)]
  rw [Function.update_self]
  congr 1
  apply Finset.prod_congr rfl
  intro j hj
  rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]

private theorem ratios {A X Y : CT n} (hd : R.det (R.first A) ≠ 0)
    (hx : RankOne X) (hy : RankOne Y) (hs : X + Y = A) :
    ∀ k, ∃ a : ℂ, R.slice k X = a • R.first X := by
  obtain ⟨_,f,rfl⟩ := hx
  have hn : f R.i (R.x R.i) ≠ 0 := by
    intro he
    have hz : R.first (Outer f) = 0 := by
      funext q
      simp only [first, slice_entry, he, zero_mul, Pi.zero_apply]
    rw [← hs, first_add, hz, zero_add] at hd
    exact hd (R.rankOne_det hy)
  intro k
  refine ⟨f R.i k / f R.i (R.x R.i), ?_⟩
  funext q
  simp only [first, slice_entry, Pi.smul_apply, smul_eq_mul]
  field_simp

private theorem det_mix {X Y : ArraySpace n} (h : R.det X = 0) (h' : R.det Y = 0)
    (a b : ℂ) : R.det (a • X + b • Y) = a*b*R.det (X+Y) := by
  calc
    _ = a*b*R.det (X+Y) + (a^2-a*b)*R.det X + (b^2-a*b)*R.det Y := by
      simp [det]
      ring
    _ = _ := by rw [h,h']; ring

private theorem split_unique {X Y : ArraySpace n} (hx : R.det X = 0)
    (hy : R.det Y = 0) (hd : R.det (X+Y) ≠ 0) {a b c e : ℂ}
    (he : a • X + b • Y = c • X + e • Y) : a • X = c • X := by
  have hz : (a-c) • X + (b-e) • Y = 0 := by
    rw [sub_smul,sub_smul]
    exact (show a • X - c • X + (b • Y - e • Y) = (a • X + b • Y) - (c • X + e • Y)
      by abel).trans (sub_eq_zero.mpr he)
  have ht := R.det_mix hx hy (a-c) (b-e)
  rw [hz,R.det_zero] at ht
  rcases mul_eq_zero.mp ((mul_eq_zero.mp ht.symm).resolve_right hd) with h | h
  · rw [sub_eq_zero.mp h]
  · rw [sub_eq_zero.mp h] at he
    exact add_right_cancel he

private structure Split (A X Y : CT n) (a b : ℂ) : Prop where
  sum : X + Y = A
  rankX : RankOne X
  rankY : RankOne Y
  ratioX : R.second X = a • R.first X
  ratioY : R.second Y = b • R.first Y

private theorem split_of_decomp {A : CT n} {f : Fin 2 → CT n}
    (hd : R.det (R.first A) ≠ 0) (h : Decomposition A f) :
    ∃ a b : ℂ, R.Split A (f 0) (f 1) a b := by
  have hs := (Fin.sum_univ_two f).symm.trans h.2
  obtain ⟨a,ha⟩ := R.ratios hd (h.1 0) (h.1 1) hs (R.y R.i)
  obtain ⟨b,hb⟩ := R.ratios hd (h.1 1) (h.1 0) ((add_comm _ _).trans hs) (R.y R.i)
  exact ⟨a,b,hs,h.1 0,h.1 1,ha,hb⟩

variable {R}
variable {A X Y U W : CT n} {a b c e : ℂ}

private theorem Split.swap (h : R.Split A X Y a b) : R.Split A Y X b a :=
  ⟨(add_comm _ _).trans h.sum,h.rankY,h.rankX,h.ratioY,h.ratioX⟩

private theorem Split.distinct (h : R.Split A X Y a b) (hm : R.minor A ≠ 0) : a ≠ b := by
  intro he
  have hlin : R.second A = b • R.first A := by
    rw [← h.sum,second_add,first_add,h.ratioX,h.ratioY,he,smul_add]
  apply hm
  unfold minor
  rw [hlin]
  simp
  ring

private theorem Split.pencil (h : R.Split A X Y a b) (z : ℂ) :
    R.second A - z • R.first A =
      (a-z) • R.first X + (b-z) • R.first Y := by
  rw [← h.sum,second_add,first_add,h.ratioX,h.ratioY,smul_add,sub_smul,sub_smul]
  abel

private theorem Split.characteristic (h : R.Split A X Y a b) (z : ℂ) :
    R.det (R.second A - z • R.first A) = (a-z)*(b-z)*R.det (R.first A) := by
  rw [h.pencil, R.det_mix (R.rankOne_det h.rankX) (R.rankOne_det h.rankY),
      ← first_add, h.sum]

private theorem Split.matching (h : R.Split A X Y a b) (g : R.Split A U W c e)
    (hd : R.det (R.first A) ≠ 0) : a = c ∨ a = e := by
  have he := (g.characteristic a).symm.trans (h.characteristic a)
  rw [sub_self, zero_mul, zero_mul] at he
  rcases mul_eq_zero.mp ((mul_eq_zero.mp he).resolve_right hd) with h' | h'
  · exact Or.inl (sub_eq_zero.mp h').symm
  · exact Or.inr (sub_eq_zero.mp h').symm

private theorem Split.recover (h : R.Split A X Y a b) (g : R.Split A U W a b)
    (hd : R.det (R.first A) ≠ 0) (hn : a ≠ b) : X = U ∧ Y = W := by
  have he := (h.pencil b).symm.trans (g.pencil b)
  simp only [sub_self,zero_smul,add_zero,smul_right_inj (sub_ne_zero.mpr hn)] at he
  have hs := h.sum.trans g.sum.symm
  have he' : R.first Y = R.first W := by
    have hh := congrArg R.first hs
    rw [first_add,first_add,he] at hh
    exact add_left_cancel hh
  have hd' : R.det (R.first X + R.first Y) ≠ 0 := by rw [← first_add,h.sum]; exact hd
  have hslice (k : Fin (n R.i)) : R.slice k X = R.slice k U := by
    obtain ⟨a',ha⟩ := R.ratios hd h.rankX h.rankY h.sum k
    obtain ⟨b',hb⟩ := R.ratios hd h.rankY h.rankX h.swap.sum k
    obtain ⟨c',hc⟩ := R.ratios hd g.rankX g.rankY g.sum k
    obtain ⟨e',he''⟩ := R.ratios hd g.rankY g.rankX g.swap.sum k
    have hh := congrArg (R.slice k) hs
    rw [slice_add,slice_add,ha,hb,hc,he'',← he,← he'] at hh
    rw [ha,hc,← he]
    exact R.split_unique (R.rankOne_det h.rankX) (R.rankOne_det h.rankY) hd' hh
  have hx : X = U := by
    apply PiLp.ext
    intro q
    simpa [slice] using congrFun (hslice (q R.i)) q
  exact ⟨hx,add_left_cancel (a := X) (h.sum.trans (by rw [hx,g.sum]))⟩

theorem unique (hd : R.det (R.first A) ≠ 0) (hm : R.minor A ≠ 0) :
    UniqueSummands 2 A := by
  intro f g hf hg
  obtain ⟨a,b,h⟩ := R.split_of_decomp hd hf
  obtain ⟨c,e,k⟩ := R.split_of_decomp hd hg
  have hn := h.distinct hm
  have hb := h.swap.matching k hd
  rcases h.matching k hd with h' | h'
  · subst c
    have h' := hb.resolve_left hn.symm
    subst e
    obtain ⟨h0,h1⟩ := h.recover k hd hn
    refine ⟨Equiv.refl _, ?_⟩
    intro i
    fin_cases i
    · exact h0
    · exact h1
  · subst e
    have h' := hb.resolve_right hn.symm
    subst c
    obtain ⟨h0,h1⟩ := h.recover k.swap hd hn
    refine ⟨Equiv.swap 0 1, ?_⟩
    intro i
    fin_cases i
    · simpa using h0
    · simpa using h1

end Frame

/-- The all-ones summand and a single-entry summand supply an exact-rank witness. -/
private def onesTensor (n : Fin d → ℕ) : CT n :=
  Outer (dims := n) (fun _ _ => 1)

private def hotTensor (q : Entry n) : CT n :=
  Outer (dims := n) (fun j k => if k = q j then 1 else 0)

private theorem ones_apply (q : Entry n) : onesTensor n q = 1 := by
  simp [onesTensor, Outer]

private theorem hot_apply (q : Entry n) : hotTensor q q = 1 := by
  simp [hotTensor, Outer]

private theorem hot_miss {q p : Entry n} (j : Fin d) (h : p j ≠ q j) :
    hotTensor q p = 0 := by
  simp only [hotTensor, Outer, PiLp.toLp_apply]
  apply Finset.prod_eq_zero (Finset.mem_univ j)
  simp [h]

private def specimen (q : Entry n) := onesTensor n + hotTensor q

private theorem specimen_apply (q : Entry n) : specimen q q = 2 := by
  simp only [specimen, PiLp.add_apply, ones_apply, hot_apply]
  norm_num

private theorem specimen_miss {q p : Entry n} (j : Fin d) (h : p j ≠ q j) :
    specimen q p = 1 := by
  simp only [specimen, PiLp.add_apply, ones_apply, hot_miss j h, add_zero]

private theorem specimen_rank (R : Frame n) (q : Entry n)
    (hd : R.det (R.first (specimen q)) ≠ 0) : ExactRank 2 (specimen q) := by
  constructor
  · refine ⟨![onesTensor n, hotTensor q], ?_, ?_⟩
    · intro k
      fin_cases k
      · change RankOne (onesTensor n)
        refine ⟨?_,fun _ _ => 1,rfl⟩
        intro hz
        have he := ones_apply q
        rw [hz] at he
        exact zero_ne_one (α := ℂ) he
      · change RankOne (hotTensor q)
        refine ⟨?_,fun j k => if k = q j then 1 else 0,rfl⟩
        intro hz
        have he := hot_apply q
        rw [hz] at he
        exact zero_ne_one (α := ℂ) he
    · rw [Fin.sum_univ_two]
      rfl
  · rintro s hs ⟨g,hg,he⟩
    rw [← he] at hd
    interval_cases s
    · simp [Frame.first, Frame.slice, Frame.det] at hd
    · rw [Fin.sum_univ_one] at hd
      exact hd (R.rankOne_det (hg 0))

private theorem Frame.good (R : Frame n) (k : Fin d)
    (hji : R.j ≠ R.i) (hki : k ≠ R.i) (hkj : k ≠ R.j)
    (hxy : ∀ l, R.x l ≠ R.y l) :
    ∃ A : CT n, ExactRank 2 A ∧ R.det (R.first A) ≠ 0 ∧ R.minor A ≠ 0 := by
  let q := update R.y R.i (R.x R.i)
  let A := specimen q
  have h₀ : R.first A R.x = 1 := by
    apply specimen_miss k
    simpa [q,Function.update_of_ne hki] using hxy k
  have h₁ : R.first A R.y = 2 := specimen_apply q
  have h₂ : R.first A (update R.x R.j (R.y R.j)) = 1 := by
    apply specimen_miss k
    simpa [q,Function.update_of_ne hki, Function.update_of_ne hkj] using hxy k
  have h₃ : R.first A (update R.y R.j (R.x R.j)) = 1 := by
    apply specimen_miss R.j
    simpa [q,Function.update_of_ne hji] using hxy R.j
  have h₄ (p : Entry n) : R.second A p = 1 := by
    apply specimen_miss R.i
    simpa [q] using (hxy R.i).symm
  have hd : R.det (R.first A) ≠ 0 := by
    unfold det
    rw [h₀,h₁,h₂,h₃]
    norm_num
  refine ⟨A,specimen_rank R q hd,hd,?_⟩
  unfold minor
  rw [h₀,h₁,h₄,h₄]
  norm_num

end RankTwo

/-- Every format with at least three modes of dimensions at least two
is generically complex-identifiable at rank two. -/
theorem rankTwo_generic {d : ℕ} {n : Fin d → ℕ} (hd : 3 ≤ d) (hn : ∀ j, 2 ≤ n j) :
    GenericComplexIdentifiable n 2 := by
  let i : Fin d := ⟨0,by omega⟩
  let j : Fin d := ⟨1,by omega⟩
  let k : Fin d := ⟨2,by omega⟩
  let x : Entry n := fun l => ⟨0,by have := hn l; omega⟩
  let y : Entry n := fun l => ⟨1,by have := hn l; omega⟩
  let R : RankTwo.Frame n := ⟨i,j,x,y⟩
  obtain ⟨A,hr,h₁,h₂⟩ := R.good k
    (fun h => (by decide : (1 : ℕ) ≠ 0) (congrArg Fin.val h))
    (fun h => (by decide : (2 : ℕ) ≠ 0) (congrArg Fin.val h))
    (fun h => (by decide : (2 : ℕ) ≠ 1) (congrArg Fin.val h))
    (by intro l; exact fun h => Nat.zero_ne_one (congrArg Fin.val h))
  refine ⟨R.polynomial, ⟨A,hr,?_⟩,?_⟩
  · rw [RankTwo.Frame.eval_polynomial]
    exact mul_ne_zero h₁ h₂
  · intro B _ h
    rw [RankTwo.Frame.eval_polynomial] at h
    exact RankTwo.Frame.unique (left_ne_zero_of_mul h) (right_ne_zero_of_mul h)

end TR05
