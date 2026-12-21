module
public import SP03.SliceReduce

/-! A Bézout bound after eliminating all rectangular entries. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Gauge.Slice
open Matrix
variable {m r : ℕ} {R : Type} [CommRing R]
variable {U Z : ComplexMat m} {A B : Thin m r}

open MvPolynomial

theorem red_degree (U : ComplexMat m) (y : Full m r → ℂ) (i : Param r) :
    (reduced U y i).totalDegree ≤ 8*m*r := by
  let J := (std m ℂ).map (C : ℂ →+* Pol (Param r))
  let V := U.map (C : ℂ →+* Pol (Param r))
  let M := op J V (X : Param r → Pol (Param r))
  have j : deg J 0 := deg.const _
  have a (b : Bool) : deg (alt (X : Param r → Pol (Param r)) b) 1 := by
    intro i k
    cases b <;> simp [alt] <;> split_ifs <;> simp
  have t : deg M 1 := by
    apply operator_deg j (deg.const _) _ _ (deg.id.raise (by decide)) (a false) (a true)
    · intro i k; simp
    · intro i k
      simp [diagP,diagonal_apply]
      split <;> simp
  let v := M.adjugate *ᵥ vec (C ∘ y)
  let n := Fintype.card (Row m r)
  have b (i) : (vec ((C : ℂ →+* Pol (Param r)) ∘ y) i).totalDegree ≤ 1 := by simp [vec]
  have u : deg (fstM v) n := fun i k => t.cr b (.inl (i,k))
  have w : deg (sndM v) n := fun i k => t.cr b (.inr (i,k))
  rw [show 8*m*r=2*n by simp [n,Cell,Idx]; ring]
  have p : (M.det^2).totalDegree ≤ 2*n :=
    (totalDegree_pow _ _).trans (Nat.mul_le_mul_left 2 t.det)
  apply (totalDegree_sub _ _).trans
  apply max_le
  · change (quad J v M.det i).totalDegree ≤ 2*n
    unfold quad
    dsimp only
    split_ifs
    · exact ((u.tr.mul j).mul u).raise (by omega) _ _
    · exact ((w.tr.mul j).mul w).raise (by omega) _ _
    · exact (totalDegree_sub _ _).trans (max_le ((u.tr.mul u).raise (by omega) _ _) p)
  · apply (totalDegree_mul _ _).trans
    change (M.det^2).totalDegree + (C (y (.inl i)) : Pol (Param r)).totalDegree ≤ 2*n
    rwa [totalDegree_C,add_zero]

theorem op_unit (r : ℕ) (u : IsUnit U.det) : IsUnit (op (std m ℂ) U (0 : Param r → ℂ)).det := by
  rw [← Matrix.isUnit_iff_isUnit_det,← mulVec_injective_iff_isUnit]
  intro x y e
  have h : op (std m ℂ) U 0 *ᵥ (x-y) = 0 := by rw [mulVec_sub,e,sub_self]
  rw [← Gauge.split (x-y),op_zero] at h
  have a (b) : alt (0 : Param r → ℂ) b=0 := by ext; simp [alt]
  have p : diagP (0 : Param r → ℂ) = 0 := rfl
  simp only [p,show diagonal (0:Fin r → ℂ)=0 by ext; simp [diagonal_apply],a,Matrix.mul_zero,add_zero] at h
  have s := congrArg (fun M : Thin m r => U⁻¹*M) h.1
  rw [Matrix.mul_zero,← Matrix.mul_assoc,nonsing_inv_mul _ u,Matrix.one_mul] at s
  have t := congrArg (fun M : Thin m r => Uᵀ⁻¹*M) h.2
  rw [← s,Matrix.mul_zero,← Matrix.mul_assoc,nonsing_inv_mul _ (by rwa [det_transpose]),
    Matrix.one_mul] at t
  apply sub_eq_zero.mp
  rw [← Gauge.split (x-y),← s,← t]
  exact Gauge.split (0 : Row m r → ℂ)

def minor (r : ℕ) (U : ComplexMat m) : Pol (Full m r) :=
  (op ((std m ℂ).map C) (U.map C) (par X)).det

theorem minor_apply (U : ComplexMat m) (x : Full m r → ℂ) :
    eval x (minor r U)=(op (std m ℂ) U (par x)).det := by
  have b (M : ComplexMat m) : (M.map C).map (eval x)=M := by ext; simp
  rw [minor,RingHom.map_det,RingHom.mapMatrix_apply,op_map,b,b]
  rw [show eval x ∘ par X = par x from funext fun _ => eval_X _]

theorem par_inj {x z : Full m r → ℂ} (u : polys (rows r U) x = polys (rows r U) z)
    (k : IsUnit (op (std m ℂ) U (par x)).det) (w : par x=par z) : x=z := by
  rw [rows_apply,rows_apply] at u
  have g : op (std m ℂ) U (par x) *ᵥ vec x = op (std m ℂ) U (par z) *ᵥ vec z := congrArg vec u
  rw [← w] at g
  have b := mulVec_injective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det _).mpr k) g
  funext i
  cases i with
  | inl i => exact congrFun w i
  | inr i => exact congrFun b i

theorem frame_bound {n : ℕ} (h₀ : r ≤ m) (a : AlgebraicIndependent ℚ (flat U))
    (x : Fin n → Full m r → ℂ) (inj : Function.Injective x)
    (g : ∀ i, Good U (x i)) : n ≤ (8*m*r)^(r^2) := by
  have b : minor r U ≠ 0 := by
    intro t
    have u := minor_apply U (0 : Full m r → ℂ)
    rw [t,map_zero] at u
    exact isUnit_iff_ne_zero.mp (op_unit r (simple_independent a).1) u.symm
  obtain ⟨y,z,j,w⟩ := move x inj (fun i => (g i).zero) (fun i => (g i).rigid a) b
  have k (i) : IsUnit (op (std m ℂ) U (par (z i))).det := by
    rw [isUnit_iff_ne_zero,← minor_apply]
    exact (w i).2.2
  have q : Function.Injective (fun i => par (z i)) :=
    fun i l t => j (par_inj ((w i).1.trans (w l).1.symm) (k i) t)
  have D (i) : (reduced U y i).totalDegree ≤ 8*m*r-1+1 :=
    (red_degree U y i).trans (by omega)
  have v := simple_polynomial_bound (8*m*r-1) (smooth (reduced U y))
    (reduced U y) (fun _ _ => rfl) D _ q (fun i => reduced_zero (w i).1)
      (fun i => (reduced_rigid (w i).1 (w i).2.1 (k i)).regular)
  rw [Fintype.card_prod,Fintype.card_fin,← pow_two] at v
  by_cases p : 0 < 8*m*r
  · rwa [Nat.sub_add_cancel p] at v
  · have u : r = 0 := by
      by_contra h
      have pos : 0 < m := by omega
      exact p (by positivity)
    simpa [u] using v

end SP03.Series.Gauge.Slice
end
