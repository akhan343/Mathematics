import RA17.Graph

/-! All attainable dimensions have bounded rational bases, also for
thresholds outside the recovery specialization. -/
namespace RA17.Pencils
open MvPolynomial Matrix Module
variable {d c k t : ℕ}

def deg (k : ℕ) := 4+4*k
def mass (d k t : ℕ) :=
  (t+1)^2 + d.descFactorial k * (d.descFactorial k * (k.factorial * t^k)^2)

def gap (d k t : ℕ) := denominator (t*(d*d)) t (deg k) (mass d k t)
def height (d k t : ℕ) := mesh (gap d k t) (deg k) (mass d k t)

noncomputable section

def B (a : Probe d t → ℝ) : (Fin t → ℝ) →ₗ[ℝ] Mat d where
  toFun x := ∑ i, x i • unflatten a i
  map_add' x y := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' s x := by simp [smul_smul, Finset.smul_sum]

lemma apply_B (a : Probe d t → ℝ) (x : Fin t → ℝ) (i j : Fin d) :
    B a x i j = ∑ l, x l * a (l,i,j) := by
  simp [B, Matrix.sum_apply, unflatten]

lemma original (h : Attained d c t) :
    ∃ a : Probe d t → ℝ, Box a ∧ ∀ x : Fin t → ℝ, x ≠ 0 → d-c < (B a x).rank := by
  obtain ⟨W,hw,hd⟩ := h
  let b := Module.finBasisOfFinrankEq ℝ W hd
  let v : Probe d t → ℝ := fun p => (b p.1 : Mat d) p.2.1 p.2.2
  obtain ⟨s,hs,hb⟩ := scale_to_box v
  refine ⟨s • v,hb,fun x hx => ?_⟩
  have he : B (s • v) x = s • (b.equivFun.symm x : Mat d) := by
    rw [b.equivFun_symm_apply]
    ext i j
    simp only [apply_B, Pi.smul_apply, smul_eq_mul, v, Submodule.coe_sum,
      Submodule.coe_smul_of_tower, Matrix.smul_apply, Matrix.sum_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro l _
    ring
  rw [he,Matrix.rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero hs)]
  exact hw _ (b.equivFun.symm x).property (fun h0 =>
    (b.equivFun.symm.map_ne_zero_iff.mpr hx) (Submodule.coe_eq_zero.mp h0))

def p (d k t : ℕ) : MvPolynomial (Probe d t ⊕ Fin t) ℤ :=
  let x := fun i : Fin t => (X (.inr i) : MvPolynomial (Probe d t ⊕ Fin t) ℤ)
  ((∑ i, x i ^ 2) - 1)^2 +
    ∑ I : Fin k ↪ Fin d, ∑ J : Fin k ↪ Fin d,
      (Matrix.of fun i j => ∑ l, x l * X (.inl (l,I i,J j))).det ^ 2

theorem score_p (k : ℕ) (a : Probe d t → ℝ) (x : Fin t → ℝ) :
    score (p d k t) a x = ((∑ i, x i ^ 2) - 1)^2 + minorPower k (B a x) := by
  let f := eval₂Hom (Int.castRingHom ℝ) (Sum.elim a x)
  change f (p d k t) = _
  unfold p minorPower
  simp only [map_add, map_sub, map_one, map_sum, map_pow, RingHom.map_det]
  have he (i : Fin t) : f (X (.inr i)) = x i := eval₂Hom_X' ..
  simp_rw [he]
  congr 1
  apply Finset.sum_congr rfl
  intro I _
  apply Finset.sum_congr rfl
  intro J _
  congr 2
  ext i j
  simp [RingHom.mapMatrix_apply, apply_B, f]

theorem bound (d k t : ℕ) : Budget (deg k) (mass d k t) (p d k t) := by
  let x := fun i : Fin t => (X (.inr i) : MvPolynomial (Probe d t ⊕ Fin t) ℤ)
  let a := fun j : Probe d t => (X (.inl j) : MvPolynomial (Probe d t ⊕ Fin t) ℤ)
  have hx (i) : Budget 1 1 (x i) := Budget.var (Sum.inr i : Probe d t ⊕ Fin t)
  have ha (j) : Budget 1 1 (a j) := Budget.var (Sum.inl j : Probe d t ⊕ Fin t)
  have h1 : Budget 4 ((t+1)^2) (((∑ i, x i^2) - 1)^2) := by
    have h := Budget.sum Finset.univ _ (fun i => (hx i).square)
    simp only [Finset.card_univ,Fintype.card_fin,mul_one] at h
    rw [sq (t+1),sub_eq_add_neg]
    exact (h.add (Budget.one.neg.mono (Nat.zero_le 2) le_rfl)).square
  have h2 (I J : Fin k ↪ Fin d) : Budget (4*k) ((k.factorial * t^k)^2)
      ((Matrix.of fun i j => ∑ l, x l * a (l,I i,J j)).det ^ 2) := by
    have v (i j) := Budget.sum Finset.univ _ (fun l => (hx l).mul (ha (l,I i,J j)))
    have h := (Budget.det (Matrix.of fun i j => ∑ l, x l * a (l,I i,J j)) v).square
    rw [show k*(1+1)+k*(1+1) = 4*k by omega] at h
    simpa only [Finset.card_univ, Fintype.card_fin, mul_one,sq] using h
  have h3 := Budget.sum Finset.univ _ (fun I => Budget.sum Finset.univ _ (h2 I))
  simp only [Finset.card_univ,Fintype.card_embedding_eq,Fintype.card_fin] at h3
  exact (h1.mono (Nat.le_add_right 4 (4*k)) le_rfl).add (h3.mono (Nat.le_add_left _ _) le_rfl)

theorem wins_of_attained (h : Attained d c t) : Wins (p d (d-c+1) t) 0 := by
  obtain ⟨a,ha,hr⟩ := original h
  refine ⟨a,ha,fun x _ => ?_⟩
  rw [score_p]
  by_cases hx : x = 0
  · exact add_pos_of_pos_of_nonneg (by simp [hx]) (minorPower_nonneg _ _)
  · exact add_pos_of_nonneg_of_pos (sq_nonneg _) ((minorPower_pos _).mpr (hr x hx))

theorem homogeneity (k : ℕ) (s : ℝ) (X : Mat d) :
    minorPower k (s • X) = (s^2)^k * minorPower k X := by
  simp only [minorPower, Finset.mul_sum, Matrix.submatrix_smul, Pi.smul_apply,
    Matrix.det_smul, Fintype.card_fin, mul_pow, ← pow_mul, Nat.mul_comm k 2]

theorem on_sphere {a : Probe d t → ℝ} {ε : ℝ}
    (h : ∀ x, Box x → ε < score (p d k t) a x) {x : Fin t → ℝ} (hx : x ≠ 0) :
    ε * (∑ i, (x i)^2)^k < minorPower k (B a x) := by
  obtain ⟨s,hs,hb,hn⟩ := normalize_to_box x hx
  have h' := h _ hb
  rw [score_p, hn, sub_self, zero_pow (by decide : 2 ≠ 0), zero_add, map_smul,homogeneity] at h'
  have hv := mul_lt_mul_of_pos_right h' (pow_pos (sumSquares_pos _ hx) k)
  simp only [Pi.smul_apply,smul_eq_mul,mul_pow,← Finset.mul_sum] at hn
  rw [mul_right_comm _ (minorPower _ _), ← mul_pow, hn,one_pow,one_mul] at hv
  exact hv

/-- A rational basis of prescribed height, with a rational uniform margin for all directions. -/
theorem grid_pencil (h : Attained d c t) :
    ∃ v : Probe d t → Label (height d (d-c+1) t),
      ∀ x : Fin t → ℝ, x ≠ 0 →
        (gap d (d-c+1) t : ℝ)⁻¹ / 2 * (∑ i, (x i)^2)^(d-c+1) <
          minorPower (d-c+1) (B (point v) x) := by
  let k := d-c+1
  have e : Probe d t ≃ Fin (t*(d*d)) := Fintype.equivFinOfCardEq (by simp [Probe,Entry])
  obtain ⟨u,hu,hw⟩ := margin (bound d k t) e (Equiv.refl _) (wins_of_attained h)
  have hs : 0 < gap d k t := denom_pos ..
  have hn : 0 < height d k t := mesh_pos hs _ _
  obtain ⟨v,hv⟩ := round_box hn hu
  refine ⟨v,fun x hx => on_sphere ?_ hx⟩
  intro y hy
  have hd := score_delta (bound d k t) hs hu (point_box hn v) hy hy hv
    (by intro i; rw [sub_self,abs_zero]; exact inv_nonneg.mpr (Nat.cast_nonneg _))
  have hh : (gap d k t : ℝ)⁻¹ < score (p d k t) u y := hw _ hy
  change (gap d k t : ℝ)⁻¹ / 2 < score (p d k t) (point v) y
  linarith only [hd,hh]

theorem rational_iff : Attained d c t ↔
    ∃ v : Probe d t → Label (height d (d-c+1) t),
      Function.Injective (B (point v)) ∧ HighRank c (B (point v)).range := by
  constructor
  · intro h
    obtain ⟨v,hv⟩ := grid_pencil h
    refine ⟨v, (minorPower_pencil (k := d-c) _).mp ?_⟩
    intro x hx
    have hg : (0:ℝ) < gap d (d-c+1) t := Nat.cast_pos.mpr (denom_pos ..)
    exact lt_trans (mul_pos (half_pos (inv_pos.mpr hg))
      (pow_pos (sumSquares_pos _ hx) _)) (hv x hx)
  · rintro ⟨v,hi,hr⟩
    refine ⟨_,hr,?_⟩
    rw [LinearMap.finrank_range_of_inj hi, Module.finrank_pi, Fintype.card_fin]

#print axioms original
#print axioms bound
#print axioms homogeneity
#print axioms grid_pencil
#print axioms rational_iff
end
end RA17.Pencils
