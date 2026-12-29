module

public import TR31.Split
public import Mathlib.Combinatorics.Nullstellensatz

/-! The residual tests quantify over arbitrary integral frames for ease of
gluing. This file replaces those quantifiers by finite search spaces. -/
@[expose] public section
namespace TR31.Split

open Matrix MvPolynomial
variable {p h n u : ℕ} {a e : ℕ → ℕ}

/-- A finite type indexing just the entries of the allowed frames. -/
abbrev Index (p h n : ℕ) (a : ℕ → ℕ) :=
  Σ t : Fin (h+1), Fin (a t) × Fin n × Fin p

def colOf (c : Index p h n a) : Col p := ⟨c.1,c.2.1,c.2.2.1,c.2.2.2⟩

def pad {R : Type} [Zero R] (x : Index p h n a → R) : Frame p R :=
  fun (t,j,i,l) => if ht : t < h+1 then
    if hj : j < a t then if hi : i < n then x ⟨⟨t,ht⟩,⟨j,hj⟩,⟨i,hi⟩,l⟩ else 0
    else 0 else 0

def BoundedTest (p : ℕ) (e : ℕ → ℕ) (h n : ℕ) (a : ℕ → ℕ) (u : ℕ) : Prop :=
  ∃ (r : Fin u → Fin p → Fin n) (c : Fin u → Index p h n a)
    (x : Index p h n a → Fin (u*p+1)),
    (∀ i, RowOK e h n (fun j => (r i j).val)) ∧
    (∀ j, ColOK e h n a (colOf (c j))) ∧
    (mat e (pad (fun i => ((x i).val : ℤ)))
      (fun i j => (r i j).val) (fun j => colOf (c j))).det ≠ 0

lemma degree_det {σ : Type} {m d : ℕ} (v : σ) (A : Matrix (Fin m) (Fin m) (MvPolynomial σ ℤ))
    (hA : ∀ i j, degreeOf v (A i j) ≤ d) : degreeOf v A.det ≤ m*d := by
  rw [Matrix.det_apply']
  apply le_trans (degreeOf_sum_le _ _ _)
  apply Finset.sup_le
  intro π _
  rw [← map_intCast (MvPolynomial.C : ℤ →+* MvPolynomial σ ℤ)]
  refine (degreeOf_C_mul_le _ _ _).trans ((degreeOf_prod_le _ _ _).trans ?_)
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => hA (π i) i)

lemma small_frame (e : ℕ → ℕ) (r : Fin u → Row p) (c : Fin u → Col p)
    (x : Index p h n a → ℤ) (hx : (mat e (pad x) r c).det ≠ 0) :
    ∃ y : Index p h n a → Fin (u*p+1), (mat e (pad (fun i => ((y i).val : ℤ))) r c).det ≠ 0 := by
  classical
  let z : Index p h n a → MvPolynomial (Index p h n a) ℤ := X
  let P := (mat e (pad z) r c).det
  have hs (w : Index p h n a → ℤ) : eval w P = (mat e (pad w) r c).det := by
    unfold P
    rw [map_minor]
    congr 2
    funext ⟨t,j,i,l⟩
    simp only [Function.comp_apply,pad,z]
    split_ifs <;> simp
  have hdeg (v) : degreeOf v P ≤ u*p := by
    apply degree_det
    intro i j
    unfold mat
    rw [Matrix.of_apply]
    unfold entry
    conv_rhs => rw [← Nat.mul_one p]
    apply degree_det
    intro k l
    simp only [Matrix.of_apply,pad,z]
    split_ifs <;> simp [degreeOf_X]; split <;> omega
  let S := (Finset.range (u*p+1)).image (fun i : ℕ => (i : ℤ))
  have hcard : S.card = u*p+1 := by
    unfold S
    rw [Finset.card_image_of_injective _ Nat.cast_injective,Finset.card_range]
  by_contra! hh
  apply hx
  rw [← hs]
  suffices P = 0 by rw [this,map_zero]
  apply eq_zero_of_eval_zero_at_prod_finset P (fun _ => S)
  · intro i
    rw [hcard]
    exact Nat.lt_succ_of_le (hdeg i)
  intro w hw
  have hh' (i) : ∃ x : Fin (u*p+1), (x.val : ℤ) = w i := by
    obtain ⟨j,hj,hj'⟩ := Finset.mem_image.mp (hw i)
    exact ⟨⟨j,Finset.mem_range.mp hj⟩,hj'⟩
  choose y hy using hh'
  rw [hs,← show (fun i => ((y i).val : ℤ)) = w from funext hy]
  exact hh y

theorem finite_iff : W p e h n a u ↔ BoundedTest p e h n a u := by
  constructor
  · rintro ⟨r,c,hr,hc,x,hx⟩
    let y : Index p h n a → ℤ := fun z => x (z.1,z.2.1,z.2.2.1,z.2.2.2)
    have he : mat e (pad y) r c = mat e x r c := by
      ext i j
      simp [mat,entry,pad,y,(hc j).1,(hc j).2.1,(hr i).2.1]
    obtain ⟨w,hw⟩ := small_frame e r c y (by rwa [he])
    refine ⟨fun i j => ⟨r i j,(hr i).2.1 j⟩,
      fun j => ⟨⟨(c j).t,Nat.lt_succ_of_le (hc j).1⟩,⟨(c j).j,(hc j).2.1⟩,
        ⟨(c j).i,(hc j).2.2.1⟩,(c j).l⟩,w,hr,hc,hw⟩
  · rintro ⟨r,c,x,hr,hc,hx⟩
    exact ⟨fun i j => (r i j).val,fun j => colOf (c j),hr,hc,
      pad (fun i => ((x i).val : ℤ)),hx⟩

end TR31.Split
