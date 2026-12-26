module
public import SP03.ProjectiveCeilData

/-! A one-degree transfer for projective directions. At an integral normalized
direction X, add rows extracting the products of a homogeneous test with
x_i - X_i x_h. Distinct isolated directions contribute independent conditions
after reduction if the lower-degree tests interpolate them. In characteristic
zero the same rows kill both the jets and evaluation at the putative X.
Comparison of the two nullities avoids lifting individual isolated points. -/
@[expose] public section
noncomputable section
namespace SP03.Series.ProjectiveCeil
open Matrix Module PrimeFiber
set_option maxHeartbeats 1200000
variable {ι τ ρ σ : Type} {p n : ℕ} [Fact p.Prime]

private theorem independent_up [Fintype ι] (v : ι → τ → O p)
    (h : LinearIndependent (k p) (fun i => red p ∘ v i)) :
    LinearIndependent ℂ_[p] (fun i => inc p ∘ v i) := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro c e r
  by_contra n
  obtain ⟨a,_,u⟩ := Finset.exists_max_image Finset.univ (fun i => ‖c i‖)
    (Finset.univ_nonempty_iff.mpr ⟨r⟩)
  have t (i) : ‖c i‖ ≤ ‖c a‖ := u i (Finset.mem_univ _)
  have b : 0 < ‖c a‖ := (norm_pos_iff.mpr n).trans_le (t r)
  let d : ι → O p := fun i => ⟨c i / c a,
    (mem_iff _).mpr (by rw [norm_div]; exact div_le_one_of_le₀ (t i) b.le)⟩
  have rel (j) : ∑ i, d i * v i j = 0 := by
    apply (show Function.Injective (inc p) from Subtype.val_injective)
    have w := congrFun e j
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Function.comp_apply,Pi.zero_apply] at w
    simp only [map_sum,map_mul,map_zero,show ∀ i, inc p (d i) = c i / c a from fun _ => rfl,
      div_mul_eq_mul_div,← Finset.sum_div,w,zero_div]
  have z : ∑ i, red p (d i) • (red p ∘ v i) = 0 := by
    funext j
    simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Function.comp_apply,Pi.zero_apply,
      map_sum,map_mul,map_zero] using congrArg (red p) (rel j)
  have bad := Fintype.linearIndependent_iff.mp h (fun i => red p (d i)) z a
  rw [show d a = 1 from Subtype.ext (div_self (norm_pos_iff.mp b)),map_one] at bad
  exact one_ne_zero bad

theorem nullity_compare [Fintype τ] [Fintype ρ] (M : Matrix ρ τ (O p)) :
    finrank ℂ_[p] (M.map (inc p)).mulVecLin.ker ≤
      finrank (k p) (M.map (red p)).mulVecLin.ker := by
  classical
  have h : (M.map (red p)).rank ≤ (M.map (inc p)).rank := by
    obtain ⟨κ,a,ha,u,v⟩ := exists_linearIndependent' (k p) (M.map (red p)).col
    let := Fintype.ofInjective a ha
    have w : LinearIndependent ℂ_[p] ((M.map (inc p)).col ∘ a) :=
      independent_up (fun i => M.col (a i)) v
    rw [← finrank_span_range_col,← u,finrank_span_eq_card v,
      ← finrank_span_range_col,← finrank_span_eq_card w]
    exact Submodule.finrank_mono (Submodule.span_mono (Set.range_comp_subset_range _ _))
  have b := (M.map (red p)).mulVecLin.finrank_range_add_finrank_ker
  have c := (M.map (inc p)).mulVecLin.finrank_range_add_finrank_ker
  rw [finrank_range_mulVecLin,finrank_pi] at b c
  omega

variable {R T : Type} [CommRing R] [CommRing T]
def packed (X : Mat 4 R) (v : σ → R) : Entry 4 × σ → R :=
  fun a => X a.1.1 a.1.2 * v a.2

def cut (Q : Matrix (Entry 4 × σ) τ R) (X : Mat 4 R) (h : Entry 4) :
    Matrix (Entry 4 × σ) τ R :=
  of fun a b => Q a b - X a.1.1 a.1.2 * Q (h,a.2) b

def hold (L : Matrix ρ τ R) (Q : Matrix (Entry 4 × σ) τ R) (X : Mat 4 R) (h : Entry 4) :=
  fromRows L (cut Q X h)

theorem hold_map (f : R →+* T) (L : Matrix ρ τ R)
    (Q : Matrix (Entry 4 × σ) τ R) (X : Mat 4 R) (h : Entry 4) :
    (hold L Q X h).map f = hold (L.map f) (Q.map f) (f.mapMatrix X) h := by
  ext (i|i) j
  · rfl
  simp only [hold,cut,Matrix.map_apply,fromRows_apply_inr,of_apply,map_sub,map_mul]
  rfl

variable [Fintype τ]

theorem cut_apply (Q : Matrix (Entry 4 × σ) τ R) (X : Mat 4 R) (h : Entry 4)
    (v : τ → R) (a : Entry 4 × σ) :
    (cut Q X h *ᵥ v) a = (Q *ᵥ v) a - X a.1.1 a.1.2 * (Q *ᵥ v) (h,a.2) := by
  simp only [cut,mulVec,dotProduct,of_apply,sub_mul,Finset.sum_sub_distrib,
    Finset.mul_sum,mul_assoc]

theorem mem_hold {L : Matrix ρ τ R} {Q : Matrix (Entry 4 × σ) τ R} {X : Mat 4 R}
    {h : Entry 4} {v : τ → R} :
    v ∈ (hold L Q X h).mulVecLin.ker ↔ L *ᵥ v = 0 ∧ cut Q X h *ᵥ v = 0 := by
  rw [LinearMap.mem_ker,mulVecLin_apply,hold,fromRows_mulVec]
  constructor
  · intro y
    exact ⟨funext fun i => congrFun y (.inl i),funext fun i => congrFun y (.inr i)⟩
  rintro ⟨a,b⟩
  rw [a,b]
  funext i
  cases i <;> rfl

variable {K : Type} [Field K] {L : Matrix ρ τ K} {Q : Matrix (Entry 4 × σ) τ K}
  {X : Mat 4 K} {h : Entry 4}

theorem char_zero_gain (u : X h.1 h.2 = 1) {v : τ → K} {b : σ → K}
    (z : L *ᵥ v = 0) (m : Q *ᵥ v = packed X b) (t : b ≠ 0) :
    finrank K (L.mulVecLin.ker ⊓ Q.mulVecLin.ker : Submodule K (τ → K)) <
      finrank K (hold L Q X h).mulVecLin.ker := by
  apply Submodule.finrank_lt_finrank_of_lt
  constructor
  · intro w hw
    have c : Q *ᵥ w = 0 := hw.2
    refine mem_hold.mpr ⟨hw.1,?_⟩
    funext i
    rw [cut_apply,c]
    simp
  intro r
  have w : v ∈ (hold L Q X h).mulVecLin.ker := by
    refine mem_hold.mpr ⟨z,?_⟩
    funext i
    simp only [cut_apply,m,packed,u,one_mul,sub_self,Pi.zero_apply]
  have f : Q *ᵥ v = 0 := (r w).2
  rw [m] at f
  exact t (funext fun i => by simpa only [packed,u,one_mul,Pi.zero_apply] using congrFun f (h,i))

theorem residue_cost (W : Fin n → Mat 4 K) (b : Fin n → σ → K)
    (v : Fin n → τ → K) (z : ∀ i, L *ᵥ v i = 0)
    (m : ∀ i, Q *ᵥ v i = packed (W i) (b i))
    (li : LinearIndependent K b)
    (different : ∀ i, ∃ j k, W i j k ≠ X j k * W i h.1 h.2) :
    finrank K (hold L Q X h).mulVecLin.ker + n ≤ finrank K L.mulVecLin.ker := by
  let D := (cut Q X h).mulVecLin
  have independent : LinearIndependent K (D ∘ v) := by
    apply Fintype.linearIndependent_iff.mpr
    intro c e i
    obtain ⟨j,k,ne⟩ := different i
    let a (r : Fin n) := W r j k - X j k * W r h.1 h.2
    have r : ∑ s, (c s * a s) • b s = 0 := by
      funext l
      have q := congrFun e ((j,k),l)
      simp only [Finset.sum_apply,Function.comp_apply,D,mulVecLin_apply,Pi.smul_apply,
        smul_eq_mul,cut_apply,m,packed,Pi.zero_apply] at q
      simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply,a,sub_mul,
        mul_assoc] using q
    exact (mul_eq_zero.mp (Fintype.linearIndependent_iff.mp li _ r i)).resolve_right
      (sub_ne_zero.mpr ne)
  have l := independent.of_comp D
  let A := (hold L Q X h).mulVecLin.ker
  let B := Submodule.span K (Set.range v)
  have disj : A ⊓ B = ⊥ := by
    apply eq_bot_iff.mpr
    intro w hw
    obtain ⟨c,eq⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hw.2
    have e : D w = 0 := (mem_hold.mp hw.1).2
    rw [← eq,map_sum] at e
    simp only [map_smul] at e
    have t := Fintype.linearIndependent_iff.mp independent c e
    rw [← eq]; simp [t]
  have inside : A ⊔ B ≤ L.mulVecLin.ker := by
    refine sup_le (fun w hw => (mem_hold.mp hw).1) (Submodule.span_le.mpr ?_)
    rintro _ ⟨i,rfl⟩
    exact z i
  have dim : finrank K B = n := by rw [show B = _ from rfl,finrank_span_eq_card l,Fintype.card_fin]
  have j := Submodule.finrank_sup_add_finrank_inf_eq A B
  rw [disj,finrank_bot,add_zero,dim] at j
  exact j.ge.trans (Submodule.finrank_mono inside)

#print axioms nullity_compare
#print axioms residue_cost
end SP03.Series.ProjectiveCeil
end
