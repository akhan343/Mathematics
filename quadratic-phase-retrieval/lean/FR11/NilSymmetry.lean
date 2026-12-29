module
public import FR11.NilRank

/-! # A unipotent obstruction in real dimension seven -/
@[expose] public section
noncomputable section
namespace FR11.Rotation
open Module Fan
variable {m : ℕ} {A : Family ℝ 7 m} {T : Module.End ℝ (Vec 7)} {S : Module.End ℝ (Vec m)}

theorem nil_bound (hs : ∀ j, (A j).IsHermitian) (hr : Retrieves A)
    (h : Equivariant A T S) {r : ℕ} (hrp : 0 < r) (ht : T^(r+1) = 0)
    (hp : T^r ≠ 0) : 12 ≤ m := by
  let P := T^r
  let Q := S^(r+r)
  have hq (x y : Vec 7) : Q (B A x y) = ((r+r).choose r : ℝ) • B A (P x) (P y) :=
    leading h ht x y
  have hc : ((r+r).choose r : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos (by omega :
    r ≤ r+r)).ne'
  have hk (x : Vec 7) (y : Vec 7) (hy : y ∈ P.ker) : B A x y ∈ Q.ker := by
    rw [LinearMap.mem_ker,hq,LinearMap.mem_ker.mp hy,map_zero,smul_zero]
  have hg : minimum ℝ (finrank ℝ P.range) ≤ finrank ℝ Q.range := by
    refine restriction_rank hs hr (U := P.range) le_rfl ?_
    rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩
    change B A (P x) (P y) ∈ Q.range
    rw [← Q.range.smul_mem_iff hc,← hq]
    exact ⟨_,rfl⟩
  have hpdim := P.finrank_range_add_finrank_ker
  have hqdim := Q.finrank_range_add_finrank_ker
  rw [show finrank ℝ (Vec m) = m by simp [Vec]] at hqdim
  rw [show finrank ℝ (Vec 7) = 7 by simp [Vec]] at hpdim
  have hh : P.range ≤ P.ker := by
    rintro _ ⟨x,rfl⟩
    rw [LinearMap.mem_ker]
    change (T^r) ((T^r) x) = 0
    rw [← mul_apply_eq_comp,← pow_add,kill ht (by omega : r < r+r)]
    rfl
  have dim := Submodule.finrank_mono hh
  have h3 : finrank ℝ P.range ≤ 3 := by omega
  by_cases e : finrank ℝ P.range = 3
  · have ht' := rectangle_eight hs hr (U := P.ker) (by omega) (W := Q.ker) hk
    rw [e,real_three] at hg
    omega
  by_cases f : finrank ℝ P.range = 2
  · have ht' := subspace_bound hs hr (U := P.ker) (V := ⊤) le_top
      (show 4+1 ≤ finrank ℝ P.ker by omega) (by simp [Vec]) (S := Q.ker)
      (fun x _ => hk x) 1 rfl
    rw [f,real_two] at hg
    omega
  obtain ⟨z,hz⟩ : ∃ z, P z ≠ 0 := by
    by_contra! hn
    exact hp (LinearMap.ext fun z => hn z)
  have hd : 0 < finrank ℝ P.range :=
    finrank_pos_iff.mpr ⟨⟨⟨_,z,rfl⟩,0,fun he => hz (congrArg Subtype.val he)⟩⟩
  have hv : Q (B A z z) ≠ 0 := by
    rw [hq]
    exact smul_ne_zero hc (nonzero hs hr hz hz)
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hv
  let L := (LinearMap.proj i : Vec m →ₗ[ℝ] ℝ).comp (S^(r+r-1))
  have hL (v : Vec m) : L (S v) = Q v i := by
    change (S^(r+r-1)) (S v) i = (S^(r+r)) v i
    rw [← mul_apply_eq_comp,← pow_succ,show r+r-1+1 = r+r by omega]
  have hn (x : Vec 7) : P (T x) = 0 := by
    change (T^r) (T x) = 0
    rw [← mul_apply_eq_comp,← pow_succ,ht]
    rfl
  refine kernel_pair hs hr P (by omega) L S z hz
    (scalar_pair _ _ (B A z z) (by rw [hL]; exact hi) ?_) ?_ ?_
  · rw [hL,h z z,map_add,hq,hq,hn,map_zero,map_zero,LinearMap.zero_apply]
    simp
  · intro x hx y hy
    change (S^(r+r-1)) (B A x y) i = 0
    rw [second_kills h ht hx hy]
    rfl
  · intro x y hy
    rw [hL,LinearMap.mem_ker.mp (hk x y hy)]
    rfl

theorem nilpotent_lower (hs : ∀ j, (A j).IsHermitian) (hr : Retrieves A)
    (h : Equivariant A T S) (hn : IsNilpotent T) (hne : T ≠ 0) : 12 ≤ m := by
  obtain ⟨r,he⟩ := Nat.exists_eq_succ_of_ne_zero (pos_nilpotencyClass_iff.mpr hn).ne'
  obtain ⟨ht,hp⟩ := nilpotencyClass_eq_succ_iff.mp he
  apply nil_bound hs hr h _ ht hp
  by_contra! h0
  have := Nat.eq_zero_of_le_zero h0
  subst r
  exact hne (by simpa using ht)

#print axioms leibniz
#print axioms nilpotent_lower

end FR11.Rotation
