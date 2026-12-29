module
public import FR11.FanParity
public import FR11.GeneralOdd

/-! # Odd-dimensional cross terms for a two-coordinate sign change -/
@[expose] public section
noncomputable section
namespace FR11.Fan
open Module Matrix
variable {d m p : ℕ}

theorem odd_cross {A : Family ℝ d m} (hA : ∀ j, (A j).IsHermitian) (h : Retrieves A)
    (op : Odd p) (F : Vec p →ₗ[ℝ] Vec d) (hf : Function.Injective F)
    (G : Vec 2 →ₗ[ℝ] Vec d) (hg : Function.Injective G) (N : Submodule ℝ (Vec m))
    (hn : ∀ x y, outputs A (F x) (G y) ∈ N) : p+1 ≤ finrank ℝ N := by
  by_contra! hc
  have he : finrank ℝ N ≤ finrank ℝ (Vec p) := by
    rw [show finrank ℝ (Vec p) = p by simp [Vec]]
    exact Nat.le_of_lt_succ hc
  obtain ⟨j,hj⟩ := finrank_le_iff_exists_linearMap.mp he
  obtain ⟨g,hg'⟩ := LinearMap.exists_extend j
  have hzero (z : Vec m) (hz : z ∈ N) (hgz : g z = 0) : z = 0 := by
    let u : N := ⟨z,hz⟩
    have hu : j u = 0 := by rw [← hg']; exact hgz
    exact congrArg Subtype.val (hj (hu.trans (map_zero j).symm))
  let R (y : Vec 2) : Vec p →ₗ[ℝ] Vec p :=
    { toFun := fun x => g (outputs A (F x) (G y))
      map_add' := by
        intro x z
        rw [map_add F,← map_add g]
        apply congrArg g; funext i; exact add_dotProduct _ _ _
      map_smul' := by
        intro a x
        rw [map_smul F]
        change _ = a • g _
        rw [← map_smul g]
        apply congrArg g; funext i; exact smul_dotProduct _ _ _ }
  have hb (y : Vec 2) (hy : y ≠ 0) : (LinearMap.toMatrix' (R y)).det ≠ 0 := by
    apply IsUnit.ne_zero
    apply (isUnit_iff_isUnit_det _).mp
    apply mulVec_injective_iff_isUnit.mp
    rw [show (LinearMap.toMatrix' (R y)).mulVec = R y from
      funext (LinearMap.toMatrix'_mulVec _),← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    intro x hx
    have hz := hzero _ (hn x y) hx
    have hd := (retrieves_iff_nonsingular hA).mp h (F x) (G y) (fun i => congrFun hz i)
    exact hf ((hd.resolve_right (fun he => hy (hg (he.trans (map_zero G).symm)))).trans
      (map_zero F).symm)
  let v : ℝ → Vec 2 := fun t => ![1-2*t,t*(1-t)]
  have hv (t) : v t ≠ 0 := by
    intro eq
    have h₀ : 1-2*t = 0 := congrFun eq 0
    have h₁ : t*(1-t) = 0 := congrFun eq 1
    have ht : t = 1/2 := by linarith
    norm_num [ht] at h₁
  have hvc : Continuous v := by
    apply continuous_pi
    intro i; fin_cases i <;> simp [v] <;> fun_prop
  let f (t) := (LinearMap.toMatrix' (R (v t))).det
  have hcont : Continuous f := by
    apply Continuous.matrix_det
    apply continuous_matrix
    intro i j
    change Continuous fun t => g (outputs A (F (Pi.single j 1)) (G (v t))) i
    have hg0 := g.continuous_of_finiteDimensional
    have hG := G.continuous_of_finiteDimensional
    unfold outputs dotProduct mulVec
    fun_prop
  have hneg : R (v 1) = -R (v 0) := by
    have hvn : v 1 = -v 0 := by funext i; fin_cases i <;> norm_num [v]
    apply LinearMap.ext
    intro x
    funext i
    change g (outputs A (F x) (G (v 1))) i = -g (outputs A (F x) (G (v 0))) i
    rw [hvn,map_neg]
    have ho : outputs A (F x) (-G (v 0)) = -outputs A (F x) (G (v 0)) := by
      funext i; simp [outputs,mulVec_neg,dotProduct_neg]
    rw [ho,map_neg]; rfl
  have heq : f 1 = -f 0 := by
    unfold f
    rw [hneg,map_neg,det_neg,Fintype.card_fin,op.neg_one_pow,neg_one_mul]
  have hc0 : (0:ℝ) ∈ Set.uIcc (f 0) (f 1) := by
    rw [heq,Set.mem_uIcc]
    rcases le_total (f 0) 0 with h | h
    · exact Or.inl ⟨h,neg_nonneg.mpr h⟩
    · exact Or.inr ⟨neg_nonpos.mpr h,h⟩
  obtain ⟨t,_,ht⟩ := intermediate_value_uIcc hcont.continuousOn hc0
  exact hb _ (hv t) ht

def flip2 (x : Vec 7) : Vec 7 := ![-x 0,-x 1,x 2,x 3,x 4,x 5,x 6]

def pairSign (m : ℕ) : Prop :=
  ∃ A : Family ℝ 7 m, (∀ i, (A i).IsHermitian) ∧ Retrieves A ∧
    ∃ E : Vec m →ₗ[ℝ] Vec m, ∀ x y, E (outputs A x y) = outputs A (flip2 x) (flip2 y)

namespace PairSign

def big : Vec 5 →ₗ[ℝ] Vec 7 where
  toFun x := ![0,0,x 0,x 1,x 2,x 3,x 4]
  map_add' x y := by funext i; fin_cases i <;> simp
  map_smul' a x := by funext i; fin_cases i <;> simp

def small : Vec 2 →ₗ[ℝ] Vec 7 where
  toFun x := ![x 0,x 1,0,0,0,0,0]
  map_add' x y := by funext i; fin_cases i <;> simp
  map_smul' a x := by funext i; fin_cases i <;> simp

theorem big_inj : Function.Injective big := by
  intro x y h
  funext i
  fin_cases i
  · exact congrFun h 2
  · exact congrFun h 3
  · exact congrFun h 4
  · exact congrFun h 5
  · exact congrFun h 6

theorem small_inj : Function.Injective small := by
  intro x y h
  funext i
  fin_cases i
  · exact congrFun h 0
  · exact congrFun h 1

theorem lower (hh : pairSign m) : 15 ≤ m := by
  obtain ⟨A,hA,h,E,he⟩ := hh
  let P := (E - LinearMap.id).ker
  let N := (E + LinearMap.id).ker
  have hfb (x) : flip2 (big x) = big x := by funext i; fin_cases i <;> simp [big,flip2]
  have hfs (x) : flip2 (small x) = -small x := by funext i; fin_cases i <;> simp [small,flip2]
  have hp : 9 ≤ finrank ℝ P := by
    rw [← exact_five]
    apply restriction_rank (U := big.range) hA h
    · simp [LinearMap.finrank_range_of_inj big_inj,Vec]
    · rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩
      change E _ - _ = 0
      rw [he,hfb,hfb,LinearMap.id_apply,sub_self]
  have hn : 6 ≤ finrank ℝ N := by
    apply odd_cross hA h (by decide : Odd 5) big big_inj small small_inj
    intro x y
    change E _ + _ = 0
    rw [he,hfb,hfs]
    funext i; simp [outputs,mulVec_neg,dotProduct_neg]
  have dis : P ⊓ N = ⊥ := by
    apply eq_bot_iff.mpr
    intro x hx
    have he' : E x - x = 0 := hx.1
    have ho' : E x + x = 0 := hx.2
    rw [sub_eq_zero.mp he'] at ho'
    funext i
    have h' : x i + x i = 0 := congrFun ho' i
    change x i = 0
    linarith
  have heq := P.finrank_sup_add_finrank_inf_eq N
  rw [dis,finrank_bot,add_zero] at heq
  have hle := (P ⊔ N).finrank_le
  rw [show finrank ℝ (Vec m) = m by simp [Vec]] at hle
  omega

end PairSign
end FR11.Fan

namespace FR11.Fan
open Matrix
variable {d m : ℕ}

/-- Two pairs of parallel products give an orientation constraint. -/
theorem parallel_sign {A : Family ℝ d m} (hA : ∀ i, (A i).IsHermitian) (h : Retrieves A)
    {x y z w : Vec d} (hx : ∀ t : ℝ, x + t • y ≠ 0) (hz : ∀ t : ℝ, z + t • w ≠ 0)
    {a b : ℝ} (hb : b ≠ 0)
    (ha : outputs A x z = a • outputs A y w)
    (hc : outputs A x w = b • outputs A y z) : a * b < 0 := by
  by_contra! hp
  have hd : 0 ≤ a/b := by
    rw [show a/b = (a*b)/(b^2) by field_simp]
    exact div_nonneg hp (sq_nonneg _)
  let s := Real.sqrt (a/b)
  have hs : s^2*b = a := by rw [Real.sq_sqrt hd,div_mul_cancel₀ _ hb]
  apply hx (-b*s)
  exact ((retrieves_iff_nonsingular hA).mp h (x+(-b*s) • y) (z+s • w) (fun i => by
    have h₁ : x ⬝ᵥ (A i *ᵥ z) = a * (y ⬝ᵥ (A i *ᵥ w)) := congrFun ha i
    have h₂ : x ⬝ᵥ (A i *ᵥ w) = b * (y ⬝ᵥ (A i *ᵥ z)) := congrFun hc i
    simp only [mulVec_add,mulVec_smul,add_dotProduct,smul_dotProduct,dotProduct_add,
      dotProduct_smul,smul_eq_mul,h₁,h₂,← hs]
    ring)).resolve_right (hz s)

end FR11.Fan

namespace FR11.Fan
open Matrix
variable {d m : ℕ}

/-- On four pairwise independent vectors the three pairs of opposite
edges cannot all have proportional polar outputs. -/
theorem opposite_edges {A : Family ℝ d m} (hA : ∀ i, (A i).IsHermitian) (h : Retrieves A)
    {x y z w : Vec d} (hxy : ∀ t : ℝ, x + t • y ≠ 0) (hxz : ∀ t : ℝ, x + t • z ≠ 0)
    (hxw : ∀ t : ℝ, x + t • w ≠ 0) (hyz : ∀ t : ℝ, y + t • z ≠ 0)
    (hyw : ∀ t : ℝ, y + t • w ≠ 0) (hzw : ∀ t : ℝ, z + t • w ≠ 0)
    {a b c : ℝ} (hb : b ≠ 0) (hc : c ≠ 0)
    (h₁ : outputs A x y = a • outputs A z w)
    (h₂ : outputs A x z = b • outputs A y w)
    (h₃ : outputs A x w = c • outputs A y z) : False := by
  have hs (x y) : outputs A x y = outputs A y x :=
    funext fun i => bilinear_symm (hA i) _ _
  have hbc := parallel_sign hA h hxy hzw hc h₂ h₃
  have hac := parallel_sign hA h hxz hyw hc h₁ (h₃.trans (by rw [hs y z]))
  have hab := parallel_sign (a := a) hA h hxw hyz hb (h₁.trans (by rw [hs z w]))
    (h₂.trans (by rw [hs y w]))
  have hp := mul_pos_of_neg_of_neg hac hbc
  have hn := mul_nonpos_of_nonpos_of_nonneg hab.le (sq_nonneg c)
  linarith

#print axioms parallel_sign
#print axioms opposite_edges
end FR11.Fan
