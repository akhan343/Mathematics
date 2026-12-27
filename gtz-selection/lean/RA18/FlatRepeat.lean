module
public import RA18.Spectral
@[expose] public section

/-! Nonuniform integral replication to produce exactly equal row norms. -/
open Matrix Finset
noncomputable section
namespace RA18.Uniform
variable {n r : ℕ}

/-- A common denominator gives positive multiplicities for all the rows. -/
lemma multiplicities (q : Fin n → ℝ) (h : ∀ i, ∃ y : ℚ, (y:ℝ) = q i)
    (hpos : ∀ i, 0 < q i) :
    ∃ L : ℕ, 0 < L ∧ ∃ p : Fin n → ℕ, (∀ i, 0 < p i) ∧
      ∀ i, (p i : ℝ) = (L:ℝ) * q i := by
  choose y hy using h
  have hnum (i) : ((y i).num.natAbs:ℝ) = ((y i).den:ℝ) * q i := by
    have hh : 0 < (y i:ℝ) := by rw [hy]; exact hpos i
    have hn := Rat.num_pos.mpr (Rat.cast_pos.mp hh)
    have hd : 0 < ((y i).den:ℝ) := by exact_mod_cast (y i).den_pos
    rw [← Int.cast_natCast,Int.natCast_natAbs,abs_of_pos hn,← hy i,Rat.cast_def]
    field_simp
  let d := fun i => (y i).den
  let L := ∏ i, d i
  let p := fun i => (∏ j ∈ univ.erase i, d j) * (y i).num.natAbs
  have hL : 0 < L := prod_pos (fun i _ => Rat.den_pos _)
  have hp (i) : (p i:ℝ) = (L:ℝ) * q i := by
    unfold p L
    rw [← prod_erase_mul _ _ (mem_univ i),Nat.cast_mul,Nat.cast_mul,hnum,mul_assoc]
  refine ⟨L,hL,p,fun i => ?_,hp⟩
  have hp' : 0 < (p i:ℝ) := by rw [hp]; exact mul_pos (by positivity) (hpos i)
  exact_mod_cast hp'

/-- Select on the equal-norm repetition of the given frame, then pull the choice
back to the original frame. The squared inverse constant is multiplied by
the ratio of mean to minimum row leverage relative to the original scale. -/
theorem flatten (hr : 0 < r) (hn : r < n) (V : Frame (Fin n) r) (ho : ortho V)
    (hq : ∀ i, ∃ q : ℚ, (q:ℝ) = (V * Vᵀ) i i)
    (b : ℝ) (hb : 0 < b) (hl : ∀ i, b ≤ (V * Vᵀ) i i)
    (C : ℝ) (hc : 0 < C)
    (h : ∀ m : ℕ, r < m → ∀ W : Frame (Fin m) r, ortho W →
      (∀ i, (W * Wᵀ) i i = (r:ℝ)/m) →
      ∃ e : Fin r ↪ Fin m, ∀ x, x ⬝ᵥ x ≤ (C * m) * ((rows W e *ᵥ x) ⬝ᵥ (rows W e *ᵥ x))) :
    ∃ e : Fin r ↪ Fin n, ∀ x, x ⬝ᵥ x ≤ (C * r / b) * ((rows V e *ᵥ x) ⬝ᵥ (rows V e *ᵥ x)) := by
  obtain ⟨L,hL,p,hp,he⟩ := multiplicities (fun i => (V * Vᵀ) i i) hq
    (fun i => hb.trans_le (hl i))
  have hL' : (0:ℝ) < L := by exact_mod_cast hL
  let T := (i : Fin n) × Fin (p i)
  let m := Fintype.card T
  let E : Fin m ≃ T := (Fintype.equivFin T).symm
  let tag := fun i : Fin m => (E i).1
  have hcard : m = ∑ i, p i := by simp [m,T,Fintype.card_sigma]
  have hm : r < m := by
    apply hn.trans_le
    rw [hcard]
    simpa using sum_le_sum (s := univ) (fun i _ => (show 1 ≤ p i from hp i))
  have htotal : ∑ i, (V * Vᵀ) i i = (r:ℝ) := by
    change Matrix.trace (V * Vᵀ) = _
    rw [trace_mul_comm,show Vᵀ * V = 1 from ho,trace_one,Fintype.card_fin]
  have hm' : (m:ℝ) = (L:ℝ) * r := by
    rw [hcard,Nat.cast_sum]
    simp_rw [he]
    rw [← Finset.mul_sum,htotal]
  let s := fun i => (Real.sqrt (p i:ℝ))⁻¹
  have hs (i) : s i ^ 2 = 1 / (p i:ℝ) := by
    unfold s
    rw [inv_pow,Real.sq_sqrt (Nat.cast_nonneg _),one_div]
  let A : Frame (Fin n) r := Matrix.of fun i j => s i * V i j
  let W := A.submatrix tag id
  have ho' : ortho W := by
    unfold ortho
    ext j k
    calc
      (Wᵀ * W) j k = ∑ a : Fin m, A (tag a) j * A (tag a) k := rfl
      _ = ∑ t : T, A t.1 j * A t.1 k := E.sum_comp (fun t : T => A t.1 j * A t.1 k)
      _ = ∑ i, (p i:ℝ) * (A i j * A i k) := by simp [T,Fintype.sum_sigma,nsmul_eq_mul]
      _ = ∑ i, V i j * V i k := by
        apply sum_congr rfl
        intro i _
        have huv : A i j * A i k = (s i)^2 * (V i j * V i k) := by
          simp only [A,of_apply]
          ring
        have hp' : 0 < (p i:ℝ) := by exact_mod_cast hp i
        rw [huv,hs]
        field_simp
      _ = _ := congrFun (congrFun ho j) k
  have hwn (a) : (W * Wᵀ) a a = (r:ℝ) / m := by
    calc
      _ = (s (tag a))^2 * (V * Vᵀ) (tag a) (tag a) := by
        simp only [Matrix.mul_apply,transpose_apply,W,submatrix_apply,A,of_apply,id_eq,Finset.mul_sum]
        exact sum_congr rfl fun j _ => by ring
      _ = _ := by
        have hx := hb.trans_le (hl (tag a))
        have hr' : (0:ℝ) < r := by exact_mod_cast hr
        rw [hs,he,hm']
        field_simp
  obtain ⟨e,hE⟩ := h m hm W ho' hwn
  have hd : (rows W e).det ≠ 0 := by
    intro hz
    obtain ⟨x,hx,hz⟩ := exists_mulVec_eq_zero_iff.mpr hz
    specialize hE x
    rw [hz,zero_dotProduct,mul_zero] at hE
    exact (self_pos hx).not_ge hE
  have hi : Function.Injective (tag ∘ e) := by
    intro i j hij
    by_contra hne
    exact hd (det_zero_of_row_eq hne (show rows W e i = rows W e j from congrArg A hij))
  let g : Fin r ↪ Fin n := ⟨tag ∘ e,hi⟩
  refine ⟨g,fun x => ?_⟩
  have hrow (i : Fin r) : (rows W e *ᵥ x) i = s (g i) * (rows V g *ᵥ x) i := by
    change (∑ j, s (g i) * V (g i) j * x j) = s (g i) * (∑ j, V (g i) j * x j)
    simp [mul_assoc,Finset.mul_sum]
  have he' : (rows W e *ᵥ x) ⬝ᵥ (rows W e *ᵥ x) ≤
      1 / ((L:ℝ) * b) * ((rows V g *ᵥ x) ⬝ᵥ (rows V g *ᵥ x)) := by
    rw [dotProduct,dotProduct,Finset.mul_sum]
    apply sum_le_sum
    intro i _
    rw [hrow,← sq,mul_pow,hs,he,← sq]
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left zero_le_one (mul_pos hL' hb)
      (mul_le_mul_of_nonneg_left (hl _) hL'.le)) (sq_nonneg _)
  apply (hE x).trans
  apply (mul_le_mul_of_nonneg_left he' (mul_nonneg hc.le (Nat.cast_nonneg m))).trans
  apply le_of_eq
  rw [hm']
  field_simp

#print axioms flatten

end RA18.Uniform
