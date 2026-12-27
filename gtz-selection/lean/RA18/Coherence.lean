module
public import RA18.SharpCases
@[expose] public section
/-! Selecting three rows from five separated real directions. -/
open Matrix Finset
noncomputable section
namespace RA18
namespace Coherence
namespace Sharp
open Tag

variable {u : U}

private lemma orient (x y : V) : x ⬝ᵥ negIf (decide (0 < x ⬝ᵥ y)) y ≤ 0 := by
  by_cases h : 0 < x ⬝ᵥ y
  · simpa [negIf,h] using h.le
  simpa [negIf,h] using le_of_not_gt h

private lemma start (h : Bad u) (a : Mark M (gram u 0 1)) (b : Mark M (gram u 0 2))
    (g : Mark p (gram u 1 2)) : False := by
  let flip := ![false,false,false,decide (0 < gram u 0 3),decide (0 < gram u 0 4)]
  exact impossible (h.shift Function.injective_id flip) a b g
    (orient (u 0) (u 3)) (orient (u 0) (u 4))

private lemma unique_small (h : Bad u) (ha : gram u 0 1 ≤ 0) (hb : gram u 0 2 ≤ 0)
    (hg : 0 < gram u 1 2) : False := by
  have hh := h.fail 0 1 2 (by decide) (by decide) (by decide)
  have plus : Mark P (gram u 1 2) ∨ Mark p (gram u 1 2) := by
    have he := (abs_of_pos hg).symm
    rcases le_total d |gram u 1 2| with hx|hx
    · exact Or.inl ⟨h.bound 1 2 (by decide),he,hx⟩
    · exact Or.inr ⟨h.bound 1 2 (by decide),he,hx⟩
  rcases split_minus (h.bound 0 1 (by decide)) ha with a|a <;>
    rcases split_minus (h.bound 0 2 (by decide)) hb with b|b <;>
    rcases plus with g|g
  · exact all_large hh a b g rfl rfl rfl rfl
  · exact start h a b g
  · exact start (h.shift (p := ![1,0,2,3,4]) (by decide) ![false,false,true,false,false])
      a.sym (g.flip false true) (b.flip false true)
  · exact mixed (h.fail 2 0 1 (by decide) (by decide) (by decide)) b.sym g.sym a rfl rfl rfl rfl
  · exact start (h.shift (p := ![2,0,1,3,4]) (by decide) ![false,false,true,false,false])
      b.sym (g.sym.flip false true) (a.flip false true)
  · exact mixed (h.fail 1 0 2 (by decide) (by decide) (by decide)) a.sym g b rfl rfl rfl rfl
  · exact mixed hh a b g rfl rfl rfl rfl
  · exact all_small hh a b g rfl rfl rfl

private lemma first_three {i j : Fin 5} (hi : i ≠ 0) (hj : j ≠ 0) (hne : i ≠ j) :
    ∃ p : Equiv.Perm (Fin 5), p 0 = 0 ∧ p 1 = i ∧ p 2 = j := by
  let e := Equiv.swap 1 i
  have he : e 0 = 0 := Equiv.swap_apply_of_ne_of_ne (by decide) hi.symm
  have hi' : e 1 = i := Equiv.swap_apply_left _ _
  have hy : e.symm j ≠ 1 := fun h => hne (hi'.symm.trans
    ((congrArg e h.symm).trans (e.apply_symm_apply _)))
  have hz : e.symm j ≠ 0 := fun h => hj (((e.apply_symm_apply j).symm.trans (congrArg e h)).trans he)
  refine ⟨(Equiv.swap 2 (e.symm j)).trans e,?_,?_,?_⟩
  · rw [Equiv.trans_apply,Equiv.swap_apply_of_ne_of_ne (by decide) hz.symm,he]
  · rw [Equiv.trans_apply,Equiv.swap_apply_of_ne_of_ne (by decide) hy.symm,hi']
  rw [Equiv.trans_apply,Equiv.swap_apply_left,e.apply_symm_apply]

lemma no_bad (h : Bad u) : False := by
  classical
  let s i := decide (i ≠ (0:Fin 5) ∧ 0 < gram u 0 i)
  let v := transform u id s
  have hv : Bad v := h.shift Function.injective_id s
  have hr (i : Fin 5) (hi : i ≠ 0) : gram v 0 i ≤ 0 := by
    have he : s 0 = false := by simp [s]
    have hh : s i = decide (0 < gram u 0 i) := by simp [s,hi]
    simp only [v,gram,transform,id_eq,he,hh]
    exact orient (u 0) (u i)
  by_cases hs : ∀ i j, i ≠ j → gram v i j ≤ 0
  · exact hv.nonpositive hs
  push Not at hs
  obtain ⟨i,j,hij,hij'⟩ := hs
  have hi : i ≠ 0 := by
    rintro rfl
    exact hij'.not_ge (hr j hij.symm)
  have hj : j ≠ 0 := by
    rintro rfl
    exact hij'.not_ge ((dotProduct_comm (v i) (v 0)).trans_le (hr i hij))
  obtain ⟨p,h0,h1,h2⟩ := first_three hi hj hij
  apply unique_small (hv.shift p.injective (fun _ => false))
  · simpa [gram,transform,negIf,h0,h1] using hr i hi
  · simpa [gram,transform,negIf,h0,h2] using hr j hj
  · simpa [gram,transform,negIf,h1,h2] using hij'

end Sharp
variable (u : Fin 5 → Fin 3 → ℝ)

private lemma pick (hu : ∀ i, u i ⬝ᵥ u i = 1)
    (hc : ∀ i j, i ≠ j → |u i ⬝ᵥ u j| ≤ cap) :
    ∃ i j k, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
      defect (u i ⬝ᵥ u j) (u i ⬝ᵥ u k) (u j ⬝ᵥ u k) ≤ 4/9 := by
  by_contra! hn
  exact Sharp.no_bad (u := u) ⟨hu,hc,hn⟩

lemma three {a b c : ℝ} (ha : |a| ≤ cap) (h : defect a b c ≤ 4/9)
    (x y z : ℝ) :
    0 ≤ 2*(x^2+y^2+z^2)+6*(a*x*y+b*x*z+c*y*z) := by
  have h1 := abs_le.mp ha
  have h2 : cap < 2/3 := by change Sharp.c < 2/3; linarith only [Sharp.chi]
  have hd : 0 < 4-9*a^2 := by
    nlinarith only [mul_pos (show 0 < 2/3 - a by linarith) (show 0 < 2/3+a by linarith)]
  apply nonneg_of_mul_nonneg_right _ (show 0 < 2*(4-9*a^2) by positivity)
  have h3 := mul_nonneg hd.le (sq_nonneg (2*x+3*a*y+3*b*z))
  have h4 := sq_nonneg ((4-9*a^2)*y+(6*c-9*a*b)*z)
  have h5 := mul_nonneg (sub_nonneg.mpr h) (sq_nonneg z)
  unfold defect at h5
  linarith only [h3,h4,h5]

private lemma row_bound {B : Frame (Fin 3) 3} (hu : ∀ i, B i ⬝ᵥ B i = 1)
    (ha : |B 0 ⬝ᵥ B 1| ≤ cap)
    (h : defect (B 0 ⬝ᵥ B 1) (B 0 ⬝ᵥ B 2) (B 1 ⬝ᵥ B 2) ≤ 4/9) :
    floorAt 3 B := by
  suffices floorAt 3 Bᵀ by simpa only [transpose_transpose] using floor_transpose this
  intro x
  rw [← gram_eval,transpose_transpose]
  have eval (i j : Fin 3) : (B * Bᵀ) i j = B i ⬝ᵥ B j := rfl
  have expand (y : Fin 3 → ℝ) i :
      ((B * Bᵀ) *ᵥ y) i = (B i ⬝ᵥ B 0) * y 0 + (B i ⬝ᵥ B 1) * y 1 + (B i ⬝ᵥ B 2) * y 2 := by
    simp only [mulVec,dotProduct,Fin.sum_univ_three,eval]
  have dot (v w : Fin 3 → ℝ) :
      v ⬝ᵥ w = v 0 * w 0 + v 1 * w 1 + v 2 * w 2 := by simp [dotProduct,Fin.sum_univ_three]
  rw [dot x x, dot x]
  simp only [expand,hu,dotProduct_comm (B 1) (B 0),dotProduct_comm (B 2) (B 0),
    dotProduct_comm (B 2) (B 1)]
  norm_num
  linarith only [three ha h (x 0) (x 1) (x 2)]

/-- A five-vector selection lemma with no isotropy or ambient-frame hypothesis. -/
theorem five (hu : ∀ i, u i ⬝ᵥ u i = 1)
    (hc : ∀ i j, i ≠ j → |u i ⬝ᵥ u j| ≤ cap) :
    ∃ e : Fin 3 ↪ Fin 5, floorAt 3 (rows (Matrix.of u) e) := by
  obtain ⟨i,j,k,hij,hik,hjk,h⟩ := pick u hu hc
  let f : Fin 3 → Fin 5 := ![i,j,k]
  have hf : Function.Injective f := by
    intro a b
    fin_cases a <;> fin_cases b <;> simp [f,hij,hik,hjk,hij.symm,hik.symm,hjk.symm]
  let e : Fin 3 ↪ Fin 5 := ⟨f,hf⟩
  exact ⟨e,row_bound (fun a => hu (e a)) (hc _ _ hij) h⟩

end Coherence


variable {ι : Type} [Fintype ι] {s : ℝ} {A : Frame ι 3}

/-- Five sufficiently large rows, separated after individual normalization. -/
def CoherentFive (A : Frame ι 3) (s : ℝ) : Prop :=
  ∃ e : Fin 5 ↪ ι, (∀ i, s ≤ A (e i) ⬝ᵥ A (e i)) ∧
    ∀ i j, i ≠ j → |A (e i) ⬝ᵥ A (e j)| ≤
      Coherence.cap * Real.sqrt (A (e i) ⬝ᵥ A (e i)) * Real.sqrt (A (e j) ⬝ᵥ A (e j))

omit [Fintype ι] in
theorem coherence_bound (hs : 0 < s) (h : CoherentFive A s) :
    ∃ e : Fin 3 ↪ ι, ∀ x : Fin 3 → ℝ,
      s * (x ⬝ᵥ x) ≤ 3 * ((rows A e *ᵥ x) ⬝ᵥ (rows A e *ᵥ x)) := by
  obtain ⟨f,hf,hc⟩ := h
  let r (i) := Real.sqrt (A (f i) ⬝ᵥ A (f i))
  have hr (i) : 0 < r i := Real.sqrt_pos_of_pos (hs.trans_le (hf i))
  have hr2 (i) : r i ^ 2 = A (f i) ⬝ᵥ A (f i) := Real.sq_sqrt (self_nn _)
  let v i := (r i)⁻¹ • A (f i)
  have row (i) : A (f i) = r i • v i := by
    simp [v,smul_smul,(hr i).ne']
  have pair (i j) : A (f i) ⬝ᵥ A (f j) = r i * r j * (v i ⬝ᵥ v j) := by
    rw [row i,row j,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,mul_assoc]
  have hv (i) : v i ⬝ᵥ v i = 1 := by
    apply mul_left_cancel₀ (mul_pos (hr i) (hr i)).ne'
    rw [← pair,mul_one,← sq,hr2]
  have hvc (i j) (hij : i ≠ j) : |v i ⬝ᵥ v j| ≤ Coherence.cap := by
    have h1 : |A (f i) ⬝ᵥ A (f j)| ≤ Coherence.cap * r i * r j := hc i j hij
    rw [pair,abs_mul,abs_of_pos (mul_pos (hr i) (hr j))] at h1
    apply le_of_mul_le_mul_left _ (mul_pos (hr i) (hr j))
    exact h1.trans_eq (by ring)
  obtain ⟨e,he⟩ := Coherence.five v hv hvc
  refine ⟨e.trans f,fun x => ?_⟩
  have hx := mul_le_mul_of_nonneg_left (he x) hs.le
  rw [Nat.cast_ofNat,mul_left_comm s 3] at hx
  apply hx.trans
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num : (0:ℝ) ≤ 3)
  rw [dotProduct,dotProduct,mul_sum]
  refine sum_le_sum fun i _ => ?_
  change s * ((v (e i) ⬝ᵥ x) * (v (e i) ⬝ᵥ x)) ≤
    (A (f (e i)) ⬝ᵥ x) * (A (f (e i)) ⬝ᵥ x)
  rw [← sq,← sq]
  conv_rhs => rw [row,smul_dotProduct,smul_eq_mul,mul_pow,hr2]
  exact mul_le_mul_of_nonneg_right (hf _) (sq_nonneg _)

/-- The weighted data need only obey an upper bound on their second moment. -/
theorem weighted_of_coherence (hs : 0 < s) (h : CoherentFive A s) (w : ι → ℝ)
    (hm : ∀ x, ∑ i, w i * ((A *ᵥ x) i)^2 ≤ s/3 * (x ⬝ᵥ x)) : Weighted A w := by
  obtain ⟨e,he⟩ := coherence_bound hs h
  refine ⟨univ.map e,by simp,fun x => (hm x).trans ?_⟩
  rw [sum_map]
  have hx := he x
  change s * (x ⬝ᵥ x) ≤ 3 * (∑ i, (rows A e *ᵥ x) i * (rows A e *ᵥ x) i) at hx
  have hh : ∀ i, ((A *ᵥ x) (e i))^2 = (rows A e *ᵥ x) i * (rows A e *ᵥ x) i := by
    intro i
    rw [sq]
    rfl
  simp_rw [hh]
  linarith only [hx]

theorem floor_of_coherence {n : ℕ} {U : Frame (Fin n) 3} (hn : 0 < n)
    (h : CoherentFive U (3/(n:ℝ))) :
    ∃ e : Fin 3 ↪ Fin n, floorAt n (rows U e) := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  obtain ⟨e,he⟩ := coherence_bound (by positivity) h
  refine ⟨e,fun x => ?_⟩
  have hx := he x
  rw [div_mul_eq_mul_div,div_le_iff₀ hp] at hx
  linarith only [hx]

end RA18
#print axioms RA18.Coherence.five
#print axioms RA18.weighted_of_coherence
#print axioms RA18.floor_of_coherence

