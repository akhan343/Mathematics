module
public import SP03.FlagAxial

/-! A right inverse to the three linearized pairing constraints at every coordinate zero. Two symmetric corrections solve the mixed block. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Flags
open Matrix Pencil
variable {m n : ℕ} {U Z : ComplexMat m}

abbrev Cells (k : ℕ) := {p : Fin k × Fin k // p.1 < p.2}
def numbering (s : Finset (Idx n)) : ↥s ≃ Fin s.card :=
  Fintype.equivFinOfCardEq (by simp)
def pick (s : Finset (Idx n)) (i : Fin s.card) := ((numbering s).symm i).val
theorem pick_mem (s : Finset (Idx n)) (i : Fin s.card) : pick s i ∈ s :=
  ((numbering s).symm i).property

abbrev Half (s : Finset (Idx n)) := Cells s.card → ℂ
abbrev Mixed (s t : Finset (Idx n)) := ↥s × ↥t → ℂ
abbrev Observations (s t : Finset (Idx n)) := Half s × Half t × Mixed s t

def upper (s : Finset (Idx n)) (f : Half s) : Table n :=
  fun i j => if hi : i∈s then if hj : j∈s then
    if h : numbering s ⟨i,hi⟩ < numbering s ⟨j,hj⟩ then
      f ⟨(numbering s ⟨i,hi⟩,numbering s ⟨j,hj⟩),h⟩ else 0 else 0 else 0

theorem upper_ok (s : Finset (Idx n)) (f : Half s) (p : Cells s.card) :
    upper s f (pick s p.val.1) (pick s p.val.2) -
      upper s f (pick s p.val.2) (pick s p.val.1) = f p := by
  rcases p with ⟨⟨i,j⟩,h⟩
  change i < j at h
  simp [upper,pick,h,not_lt_of_ge h.le]

def addOn (s t : Finset (Idx n)) (w : Mixed s t) : Table n :=
  fun i j => if h : i∈s then if k : j∈t then w (⟨i,h⟩,⟨j,k⟩) else 0 else 0

def divider (d : Fin n → ℂ) (f : Table n) : Table n :=
  fun i j => (f i j - f j i) / (d (halfIdx i)-d (halfIdx j))

def adjust (d : Fin n → ℂ) (f : Table n) : Table n :=
  fun i j => d (halfIdx i) * divider d f i j - f i j

theorem dvd_swap (d : Fin n → ℂ) (f : Table n) (i j : Idx n) :
    divider d f i j = divider d f j i := by
  rw [divider,divider,← neg_sub (f i j) (f j i),← neg_sub (d (halfIdx i)) (d (halfIdx j)),neg_div_neg_eq]

theorem adjust_swap {d : Fin n → ℂ} (a : good d) {f : Table n}
    (b : ∀ i, f i i.swap=0) (i j : Idx n) :
    adjust d f i j = adjust d f j i := by
  rw [adjust,adjust,dvd_swap d f j i]
  by_cases h : halfIdx i = halfIdx j
  · have same : i=j ∨ i=j.swap := by
      rcases i with i|i <;> rcases j with j|j <;> simp [halfIdx] at h ⊢ <;> exact h
    rcases same with rfl|rfl
    · rfl
    · rw [h,b j,show f j.swap j=0 by simpa using b j.swap]
  · have k : d (halfIdx i)-d (halfIdx j)≠0 := sub_ne_zero.mpr (a.1.ne h)
    unfold divider
    field_simp
    ring

def observe (s t : Finset (Idx n)) (d : Fin n → ℂ) :
    Motions n →ₗ[ℂ] Observations s t where
  toFun z := (fun p => both (jd d) z.1 z.1 (pick s p.val.1) (pick s p.val.2),
    fun p => both (std n ℂ) z.2 z.2 (pick t p.val.1) (pick t p.val.2),
    fun p => both (-jd d) z.1 z.2 p.1 p.2)
  map_add' x y := by
    refine Prod.ext (funext fun i => ?_) (Prod.ext (funext fun i => ?_) (funext fun i => ?_)) <;>
      simp only [both,Prod.fst_add,Prod.snd_add,Pi.add_apply,LinearMap.add_apply,
        form_add_left,form_add_right] <;> ring
  map_smul' c x := by
    refine Prod.ext (funext fun i => ?_) (Prod.ext (funext fun i => ?_) (funext fun i => ?_)) <;>
      simp only [both,Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,LinearMap.smul_apply,
        form_smul_left,form_smul_right,smul_eq_mul,RingHom.id_apply,mul_add]


theorem observe_onto {s t : Finset (Idx n)} {d : Fin n → ℂ} (a : good d)
    (b : ∀ i ∈ s, i.swap ∉ t) : Function.Surjective (observe s t d) := by
  rintro ⟨u,v,w⟩
  let A := upper s u
  let B := upper t v
  let f := addOn s t (fun p => w p - (d (halfIdx p.1.val)*B p.2 p.1-A p.1 p.2))
  have e : ∀ i, f i i.swap=0 := by
    intro i
    by_cases h : i∈s
    · simp [f,addOn,h,b _ h]
    · simp [f,addOn,h]
  let H := realize (jd d) (fun i j => A i j + adjust d f i j)
  let K := realize (std n ℂ) (fun i j => B i j + divider d f i j)
  refine ⟨(H,K),Prod.ext (funext fun p => ?_) (Prod.ext (funext fun p => ?_) (funext fun p => ?_))⟩
  · change both (jd d) H H (pick s p.val.1) (pick s p.val.2) = u p
    rw [both_eq (jd_skew d)]
    simp only [H,response_realize (jd_zero a)]
    rw [adjust_swap a e,add_sub_add_right_eq_sub]
    exact upper_ok s u p
  · change both (std n ℂ) K K (pick t p.val.1) (pick t p.val.2) = v p
    rw [both_eq std_transpose]
    simp only [K,response_realize std_zero]
    rw [dvd_swap,add_sub_add_right_eq_sub]
    exact upper_ok t v p
  · change both (-jd d) H K p.1 p.2 = w p
    rw [cross_eq]
    simp only [H,K,response_realize (jd_zero a),response_realize std_zero]
    have eq : f p.1 p.2 = w p - (d (halfIdx p.1.val)*B p.2 p.1-A p.1 p.2) := by
      simp [f,addOn,p.1.property,p.2.property]
    rw [adjust,dvd_swap d f p.2.val p.1.val,eq]
    ring

end SP03.Series.Flags
end
