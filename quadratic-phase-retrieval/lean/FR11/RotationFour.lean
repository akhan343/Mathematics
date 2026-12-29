module
public import FR11.RotationMixed

/-! # The case of two fastest rotating planes -/

@[expose] public section
noncomputable section
namespace FR11.Rotation
open Fan Module Hopf

variable {m : ℕ} {A : Family ℝ 7 m} {T : Module.End ℝ (Vec 7)} {S : Module.End ℝ (Vec m)}

private theorem pair_impossible {F : Pair} (hr : F.Regular ⊤)
    {x y : V} (hx : x ≠ 0)
    (ha : F.a x x + F.a y y = 0) (hb : F.b x x + F.b y y = 0) : False := by
  have hh := (split_of_opposite hr (Submodule.mem_top) (Submodule.mem_top) hx ha hb).full hr
  let f := (F.a x).prod (F.b x)
  have hi : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    intro z hz
    exact (hh x Submodule.mem_top z Submodule.mem_top (congrArg Prod.fst hz)
      (congrArg Prod.snd hz)).resolve_left hx
  have hd := LinearMap.finrank_le_finrank_of_injective hi
  simp [V,Quaternion.finrank_eq_four,finrank_prod] at hd

/-- If the fastest input subspace has dimension four, its doubled
frequency space has dimension at least four. -/
theorem four (hs : ∀ j, (A j).IsHermitian) (hr : Retrieves A)
    (h : Equivariant A T S) (ht : finrank ℝ (mode T 1) = 4) : 4 ≤ finrank ℝ (mode S 4) := by
  by_contra! hh
  obtain ⟨n,hn⟩ := even_mode S (by norm_num : (0:ℝ) < 4)
  obtain ⟨g,hg⟩ := compress (show finrank ℝ (mode S 4) ≤ 2 from by omega)
  let e : V ≃ₗ[ℝ] mode T 1 :=
    LinearEquiv.ofFinrankEq _ _ (by rw [ht]; exact Quaternion.finrank_eq_four)
  let f := (mode T 1).subtype.comp e.toLinearMap
  have hf (x : V) : f x ∈ mode T 1 := (e x).property
  have hi : Function.Injective f := Subtype.val_injective.comp e.injective
  let L : Fin 2 → Form := fun j =>
    LinearMap.mk₂ ℝ (fun x y => g (B A (f x) (T (f y)) + B A (f y) (T (f x))) j)
      (by intros; simp only [map_add,LinearMap.add_apply,Pi.add_apply]; ring)
      (by intros; simp only [map_smul,map_add,LinearMap.smul_apply,Pi.smul_apply,Pi.add_apply,
        smul_eq_mul]; ring)
      (by intros; simp only [map_add,LinearMap.add_apply,Pi.add_apply]; ring)
      (by intros; simp only [map_smul,map_add,LinearMap.smul_apply,Pi.smul_apply,Pi.add_apply,
        smul_eq_mul]; ring)
  have he (j : Fin 2) (x y : V) :
      L j x y = g (B A (f x) (T (f y)) + B A (f y) (T (f x))) j := rfl
  have hsym (j : Fin 2) (x y : V) : L j x y = L j y x := by rw [he,he,add_comm]
  let F : Pair := ⟨L 0,L 1,hsym 0,hsym 1⟩
  have hreg : F.Regular ⊤ := by
    intro x _ ha hb
    by_contra hx
    have hn : f x ≠ 0 := fun he => hx (hi (he.trans (map_zero _).symm))
    have hn' : T (f x) ≠ 0 := by
      intro h0
      have hh := mem.mp (hf x)
      simp [h0,hn] at hh
    apply nonzero hs hr hn hn'
    apply hg _ (doubled hs h (hf x))
    funext i
    have hz : L i x x = 0 := by fin_cases i; exact ha; exact hb
    rw [he,map_add,Pi.add_apply] at hz
    simp only [Pi.zero_apply]
    linarith
  let y := e.symm ⟨T (f 1),stable _ (hf 1)⟩
  have hy : f y = T (f 1) := by
    change (e y).val = _
    rw [show e y = _ from e.apply_symm_apply _]
  have ho (j : Fin 2) : L j 1 1 + L j y y = 0 := by
    simp only [he,hy,mem.mp (hf 1),neg_smul,one_smul,map_neg,comm hs (T (f 1)) (f 1),map_add,
      Pi.add_apply,Pi.neg_apply]
    ring
  exact pair_impossible hreg (one_ne_zero : (1:V) ≠ 0) (ho 0) (ho 1)

/-- A real spectral formulation. The largest squared frequency is
normalized to 1. We do not require the output action to be skew. -/
theorem obstruction (hs : ∀ j, (A j).IsHermitian) (hr : Retrieves A)
    (h : Equivariant A T S) (ht : mode T 1 ≠ ⊥) (hc : mode T 1 ⊔ low T = ⊤)
    {z : Vec 7} (hz : z ≠ 0) (hf : T z = 0) : 12 ≤ m := by
  have hd := Submodule.finrank_sup_add_finrank_inf_eq (mode T 1) (low T)
  rw [hc,finrank_top,show finrank ℝ (Vec 7) = 7 by simp [Vec]] at hd
  have he : finrank ℝ (D S).range + finrank ℝ (mode S 4) = m := by
    change finrank ℝ (D S).range + finrank ℝ (D S).ker = m
    simpa only [show finrank ℝ (Vec m) = m by simp [Vec]] using
      (D S).finrank_range_add_finrank_ker
  have hlow (x) (y) (hy : y ∈ low T) : outputs A x y ∈ (D S).range := low_mixed h hc x hy
  by_cases hu : finrank ℝ (mode T 1) ≤ 2
  · have h₁ := two hs hr h ht
    have h₂ := subspace_bound (r := 4) hs hr le_top (show 4+1 ≤ finrank ℝ (low T) by omega)
      (by simp [Vec]) (fun x _ => hlow x) 1 rfl
    omega
  by_cases hv : finrank ℝ (mode T 1) = 4
  · have h₁ := four hs hr h hv
    have h₂ := rectangle_eight hs hr (show 1 < finrank ℝ (low T) by omega) hlow
    omega
  obtain ⟨n,hn⟩ := even_mode T zero_lt_one
  exact le_trans (by decide : 12 ≤ 16) (six hs hr h (by omega) hz hf)

#print axioms four
#print axioms obstruction

end FR11.Rotation
