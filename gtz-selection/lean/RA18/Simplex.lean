module
public import RA18.DualEquality
@[expose] public section
/-! All multiplicities in the repeated-simplex bound. The type map may
be any surjection onto r+1 labels. Every nonsingular selection is sharp. -/
open Finset Matrix
noncomputable section
namespace RA18.Simplex
variable {n r : ℕ}
abbrev Label (r : ℕ) := Option (Fin r)
abbrev Types (n r : ℕ) := Fin n → Label r

def count (f : Types n r) (j : Label r) : ℝ :=
  ((univ.filter fun i => f i = j).card : ℝ)

lemma aggregate (f : Types n r) (v : Label r → ℝ) :
    ∑ i, v (f i) = ∑ j, count f j * v j := by
  rw [← sum_fiberwise_of_maps_to' (g := f) (t := univ) (fun i _ => mem_univ _) v]
  simp [count,nsmul_eq_mul]

lemma total (f : Types n r) : ∑ i, count f i = (n:ℝ) := by
  simpa using (aggregate f (fun _ => 1)).symm

variable {f : Types n r}
lemma pos (hf : Function.Surjective f) (j : Label r) : 0 < count f j := by
  obtain ⟨i,hi⟩ := hf j
  unfold count
  exact_mod_cast (card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩ :
    0 < (univ.filter (fun i => f i = j)).card)

lemma rest (hr : 0 < r) (hf : Function.Surjective f) (j : Label r) :
    0 < n - count f j := by
  rw [← total f, ← sum_erase_eq_sub (mem_univ _)]
  apply sum_pos (fun i _ => pos hf i)
  rw [← card_pos,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_option,
    Fintype.card_fin]
  omega

def d (f : Types n r) (i : Label r) :=
  Real.sqrt (count f i) * Real.sqrt (n - count f i)

lemma dp (hr : 0 < r) (hf : Function.Surjective f) (j : Label r) : 0 < d f j :=
  mul_pos (Real.sqrt_pos.mpr (pos hf j)) (Real.sqrt_pos.mpr (rest hr hf j))

def row (f : Types n r) (l : Label r) : Fin r → ℝ :=
  match l with
    | none => fun _ => -(d f none)⁻¹
    | some j => Pi.single j ((d f (some j))⁻¹)

def matrix (f : Types n r) : Frame (Fin n) r := Matrix.of fun i => row f (f i)

def vals (f : Types n r) (x : Fin r → ℝ) : Label r → ℝ
  | none => -(d f none)⁻¹ * ∑ i, x i
  | some j => (d f (some j))⁻¹ * x j

lemma eval (f : Types n r) (x : Fin r → ℝ) (i : Fin n) :
    (matrix f *ᵥ x) i = vals f x (f i) := by
  change row f (f i) ⬝ᵥ x = _
  cases f i
  · simp [row,vals,dotProduct,mul_sum]
  · simp [row,vals,single_dotProduct]

lemma fm (hr : 0 < r) (hf : Function.Surjective f) : full (matrix f) := by
  intro x y h
  funext j
  obtain ⟨i,hi⟩ := hf (some j)
  replace h := congrFun h i
  rw [eval,eval,hi] at h
  exact mul_left_cancel₀ (inv_pos.mpr (dp hr hf _)).ne' h

lemma zero (hr : 0 < r) (hf : Function.Surjective f) (x : Fin r → ℝ) :
    ∑ j, d f j * vals f x j = 0 := by
  rw [Fintype.sum_option]
  have h (i : Label r) := (dp hr hf i).ne'
  simp [vals,h]

lemma realize (hr : 0 < r) (hf : Function.Surjective f) (v : Label r → ℝ)
    (hv : ∑ j, d f j * v j = 0) : ∃ x, vals f x = v := by
  refine ⟨fun i => d f (some i) * v (some i),?_⟩
  rw [Fintype.sum_option] at hv
  funext j
  cases j with
  | none =>
    simp only [vals,show (∑ i, d f (some i) * v (some i)) = -d f none * v none by linarith]
    field_simp [(dp hr hf none).ne']
  | some j =>
    exact inv_mul_cancel_left₀ (dp hr hf _).ne' _

lemma extremal (hr : 0 < r) (hf : Function.Surjective f) (j : Label r) :
    ∃ v : Label r → ℝ, (∑ i, d f i * v i = 0) ∧
      0 < (∑ i ∈ univ.erase j, (v i)^2) ∧
      (∑ i, count f i * (v i)^2) = n * ∑ i ∈ univ.erase j, (v i)^2 := by
  let x (i : Label r) : ℝ := if i = j then -(n - count f i) else count f i
  let v (i : Label r) : ℝ := x i / d f i
  have h (i) : d f i * v i = x i := mul_div_cancel₀ _ (dp hr hf i).ne'
  refine ⟨v,?_,?_,?_⟩
  · rw [← add_sum_erase _ _ (mem_univ j),h]
    simp only [h,x,ite_true]
    rw [sum_congr (g := count f) rfl (fun i hi => ite_eq_right_iff.mpr fun hij => ((mem_erase.mp hi).1 hij).elim),
      sum_erase_eq_sub (mem_univ _),total]
    ring
  · apply sum_pos (fun i hi => sq_pos_of_ne_zero ?_)
    · rw [← card_pos,card_erase_of_mem (mem_univ j),card_univ,Fintype.card_option,Fintype.card_fin]
      omega
    · exact (div_pos (by simpa [x,(mem_erase.mp hi).1] using pos hf i) (dp hr hf i)).ne'
  have hd (i) : (d f i)^2 = count f i * (n-count f i) := by
    rw [d,mul_pow,Real.sq_sqrt (pos hf i).le,Real.sq_sqrt (rest hr hf i).le]
  have he (i) (hi : i ∈ univ.erase j) : (n-count f i)*(v i)^2 = count f i := by
    rw [show v i = count f i / d f i by simp [v,x,(mem_erase.mp hi).1],div_pow,hd]
    field_simp [(pos hf i).ne',(rest hr hf i).ne']
  have hj : count f j*(v j)^2 = n-count f j := by
    rw [show v j = -(n-count f j) / d f j by simp [v,x],div_pow,neg_sq,hd]
    field_simp [(pos hf j).ne',(rest hr hf j).ne']
  rw [← add_sum_erase _ _ (mem_univ j),hj,mul_sum,← eq_sub_iff_add_eq,
    ← sum_sub_distrib]
  simp_rw [← sub_mul]
  rw [sum_congr rfl he, sum_erase_eq_sub (mem_univ _),total]

lemma sharp_bound (hr : 0 < r) (hf : Function.Surjective f)
    (j : Label r) (v : Label r → ℝ) (hv : ∑ i, d f i * v i = 0) :
    ∑ i, count f i * v i ^ 2 ≤ n * ∑ i ∈ univ.erase j, (v i)^2 := by
  have h := sum_mul_sq_le_sq_mul_sq (univ.erase j) (fun i => Real.sqrt (count f i))
    (fun i => Real.sqrt (n - count f i) * v i)
  simp_rw [mul_pow,Real.sq_sqrt (pos hf _).le,Real.sq_sqrt (rest hr hf _).le,
    ← mul_assoc] at h
  change (∑ i ∈ univ.erase j, d f i * v i)^2 ≤ _ at h
  rw [sum_erase_eq_sub (mem_univ _),hv,zero_sub,neg_sq,mul_pow,
    show (d f j)^2 = count f j * (n-count f j) by
      rw [d,mul_pow,Real.sq_sqrt (pos hf j).le,Real.sq_sqrt (rest hr hf j).le],
    sum_erase_eq_sub (mem_univ _),total,mul_comm (count f j),mul_assoc] at h
  replace h := le_of_mul_le_mul_left h (rest hr hf j)
  rw [← add_sum_erase _ _ (mem_univ j),mul_sum,← le_sub_iff_add_le,← sum_sub_distrib]
  simpa only [sub_mul] using h

lemma omission (g : Fin r ↪ Label r) :
    ∃ j : Label r, ∀ v : Label r → ℝ, (∑ i, v (g i)) = ∑ i ∈ univ.erase j, v i := by
  obtain ⟨j,hj⟩ : ∃ j, j ∉ univ.map g := by
    by_contra! h
    have he : univ.map g = univ := eq_univ_of_forall h
    have hc := congrArg Finset.card he
    simp [Label] at hc
  have he : univ.map g = univ.erase j := by
    apply eq_of_subset_of_card_le
    · exact fun i hi => mem_erase.mpr ⟨fun h => hj (h ▸ hi), mem_univ _⟩
    · simp [Label]
  exact ⟨j,fun v => by rw [← he,sum_map]⟩

def U (f : Types n r) := normalizeFrame (matrix f)

lemma outputs (hr : 0 < r) (hf : Function.Surjective f) (v : Label r → ℝ)
    (hv : ∑ i, d f i * v i = 0) : ∃ z, U f *ᵥ z = v ∘ f := by
  obtain ⟨x,rfl⟩ := realize hr hf v hv
  refine ⟨root (matrix f) *ᵥ x,?_⟩
  rw [mulVec_mulVec,U,normalizeFrame,Matrix.mul_assoc,
      nonsing_inv_mul _ (root_unit (fm hr hf)),Matrix.mul_one]
  exact funext (eval f x)

lemma selected (hr : 0 < r) (hf : Function.Surjective f)
    (e : Fin r ↪ Fin n) (h : Function.Injective (f ∘ e)) :
    inverseBound n (rows (U f) e) ∧
    ∃ z, 0 < z ⬝ᵥ z ∧ z ⬝ᵥ z = n * ((rows (U f) e *ᵥ z) ⬝ᵥ (rows (U f) e *ᵥ z)) := by
  let g : Fin r ↪ Label r := ⟨_,h⟩
  obtain ⟨j,hj⟩ := omission g
  have energy (z) (v : Label r → ℝ) (hz : U f *ᵥ z = v ∘ f) :
      z ⬝ᵥ z = (∑ i, count f i * v i ^ 2) ∧
      (rows (U f) e *ᵥ z) ⬝ᵥ (rows (U f) e *ᵥ z) =
        ∑ i ∈ univ.erase j, (v i)^2 := by
    constructor
    · rw [← norm_eq (show ortho (U f) from normalized (fm hr hf)) z,hz]
      simpa only [dotProduct,← sq,Function.comp_apply] using aggregate f (fun i => (v i)^2)
    · have ht : rows (U f) e *ᵥ z = v ∘ g := funext fun i => congrFun hz (e i)
      rw [ht]
      simpa only [dotProduct,← sq,Function.comp_apply] using hj (fun i => (v i)^2)
  constructor
  · apply floor_iff_inverse.mp
    intro z
    let x := (root (matrix f))⁻¹ *ᵥ z
    have he : U f *ᵥ z = vals f x ∘ f := by
      rw [U,normalizeFrame,← mulVec_mulVec]
      exact funext (eval f x)
    obtain ⟨h1,h2⟩ := energy _ _ he
    rw [h1,h2]
    exact sharp_bound hr hf j _ (zero hr hf x)
  obtain ⟨v,hv,hpos,he⟩ := extremal hr hf j
  obtain ⟨z,hz⟩ := outputs hr hf v hv
  obtain ⟨h1,h2⟩ := energy _ _ hz
  refine ⟨z,?_,?_⟩
  · rw [h1,he]
    have hn : 0 < n := Nat.zero_lt_of_lt (hf none).choose.isLt
    exact mul_pos (by positivity) hpos
  rw [h1,h2,he]

theorem exact_selection (hr : 0 < r) (hf : Function.Surjective f) :
    ortho (U f) ∧ (∃ e, inverseBound n (rows (U f) e)) ∧
    ∀ e, (rows (U f) e).det ≠ 0 →
      inverseBound n (rows (U f) e) ∧
      ∃ z, 0 < z ⬝ᵥ z ∧ z ⬝ᵥ z = n * ((rows (U f) e *ᵥ z) ⬝ᵥ (rows (U f) e *ᵥ z)) := by
  refine ⟨normalized (fm hr hf),?_,?_⟩
  · obtain ⟨g,hg⟩ := hf.hasRightInverse
    let e : Fin r ↪ Fin n :=
      ⟨fun i => g (some i),fun _ _ h => Option.some.inj (hg.injective h)⟩
    exact ⟨e,(selected hr hf e (by
      intro i j h
      change f (g (some i)) = f (g (some j)) at h
      rw [hg _,hg _] at h
      exact Option.some.inj h)).1⟩
  intro e hd
  apply selected hr hf
  intro i j h
  by_contra hn
  apply hd
  apply Matrix.det_zero_of_row_eq hn
  funext k
  change (matrix f * (root (matrix f))⁻¹) (e i) k =
    (matrix f * (root (matrix f))⁻¹) (e j) k
  change f (e i) = f (e j) at h
  simp only [Matrix.mul_apply,matrix,Matrix.of_apply,h]

end RA18.Simplex

namespace RA18
open Simplex
variable {n r : ℕ}

theorem lower_sq (hr : 0 < r) (hn : r < n) : (n:ℝ) ≤ (t r n)^2 := by
  obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le (α := Label r) (β := Fin n)
    (by simp [Label]; omega)
  obtain ⟨f,hf⟩ := g.injective.hasLeftInverse
  obtain ⟨ho,_,he⟩ := exact_selection hr hf.surjective
  obtain ⟨e,hd,hb⟩ := (t_sq_le_iff hr hn _).mp le_rfl _ ho
  obtain ⟨z,hz,heq⟩ := (he e hd).2
  specialize hb (rows (U f) e *ᵥ z)
  rw [mulVec_mulVec,nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hd),one_mulVec] at hb
  rw [heq] at hz hb
  exact le_of_mul_le_mul_right hb (pos_of_mul_pos_right hz (by positivity))

theorem lower (hr : 0 < r) (hn : r < n) : Real.sqrt n ≤ t r n := by
  have h : 0 ≤ t r n := Real.sqrt_nonneg _
  simpa only [Real.sqrt_sq h] using Real.sqrt_le_sqrt (lower_sq hr hn)

theorem exact_iff (hr : 0 < r) (hn : r < n) :
    statement n r ↔ t r n = Real.sqrt n := by
  rw [← t_sq_le_n_iff hr hn]
  refine ⟨fun h => le_antisymm ?_ (lower hr hn),fun h => ?_⟩
  · exact Real.le_sqrt_of_sq_le h
  · rw [h,Real.sq_sqrt (by positivity)]

theorem t_small (hr : 0 < r) (hn : r < n) (hk : min r (n-r) ≤ 2) :
    t r n = Real.sqrt n := by
  apply (exact_iff hr hn).mp
  exact rank_or_corank_two hn (by omega)

#print axioms Simplex.exact_selection
#print axioms lower
#print axioms exact_iff
#print axioms t_small
end RA18
