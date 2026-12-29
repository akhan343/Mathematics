module
public import FR11.FanRows
public import FR11.Colbrook
public import FR11.Quintic

/-!
# Sharp common-kernel bounds in dimensions seven and eleven

The first complex output in the cubic construction and the last complex
output in the weighted quintic construction supply the required pairs.
These theorems optimize over all measurements with the indicated common
kernel, even when their remaining outputs have no polynomial structure.
-/
@[expose] public section
noncomputable section
namespace FR11.Fan
open Module Matrix
variable {d m n : ℕ}

def pairIndex (i : Fin n) : Fin 2 ↪ Fin (n*2) where
  toFun j := finProdFinEquiv (i,j)
  inj' _ _ h := congrArg Prod.snd (finProdFinEquiv.injective h)

/-- A literal pair of matrix rows with common kernel, including a witness
of independence of the two scalar bilinear forms. -/
def WitnessPair (A : Family ℝ d m) : Prop :=
  ∃ J : Fin 2 ↪ Fin m, ∃ U : Submodule ℝ (Vec d), d-2 ≤ finrank ℝ U ∧
    (∀ j, ∀ y ∈ U, A (J j) *ᵥ y = 0) ∧
    Function.Surjective (fun p : Vec d × Vec d => select J (outputs A p.1 p.2))

theorem WitnessPair.common {A : Family ℝ d m} (h : WitnessPair A) :
    CommonKernel A (d-2) 2 := by
  obtain ⟨J,U,hU,h,_⟩ := h
  refine ⟨U,hU,select J,select_onto J,fun x y hy => ?_⟩
  funext j
  change x ⬝ᵥ (A (J j) *ᵥ y) = 0
  rw [h _ _ hy,dotProduct_zero]

theorem pair_witness {A : Family ℝ d m} (J : Fin 2 ↪ Fin m)
    (g : Vec d →ₗ[ℝ] ℂ) (hg : Function.Surjective g)
    (h : ∀ x y j, outputs A x y (J j) =
      if j = 0 then (g x * g y).re else (g x * g y).im) : WitnessPair A := by
  refine ⟨J,g.ker,?_,?_,?_⟩
  · have hdim := g.finrank_range_add_finrank_ker
    rw [show finrank ℝ (Vec d) = d by simp [Vec],LinearMap.range_eq_top.mpr hg,
      finrank_top,Complex.finrank_real_complex] at hdim
    omega
  · intro j y hy
    funext i
    have hh := h (Pi.single i 1) y j
    rw [LinearMap.mem_ker.mp hy,mul_zero] at hh
    change (Pi.single i (1:ℝ)) ⬝ᵥ (A (J j) *ᵥ y) = _ at hh
    simpa [dotProduct,Pi.single_apply] using hh
  · intro v
    obtain ⟨x,hx⟩ := hg 1
    obtain ⟨y,hy⟩ := hg ⟨v 0,v 1⟩
    refine ⟨(x,y),?_⟩
    funext j
    change outputs A x y (J j) = v j
    rw [h,hx,hy,one_mul]
    fin_cases j <;> simp

section Cubic
open FR11.Colbrook

def low : Fan.Vec 7 →ₗ[ℝ] ℂ where
  toFun x := 5 * ((x 0 : ℂ) + Complex.I * x 1)
  map_add' x y := by simp; ring
  map_smul' a x := by simp [Complex.real_smul]; ring

theorem low_surj : Function.Surjective low := by
  intro z
  refine ⟨![z.re/5,z.im/5,0,0,0,0,0],?_⟩
  apply Complex.ext <;> simp [low] <;> ring

theorem low_coeff (x : Fan.Vec 7) : (encode x).coeff 0 = low x := by
  have h₀ : include7 x 0 = x 0 := Fin.snoc_castSucc (α := fun _ => ℝ) 0 x 0
  have h₁ : include7 x 1 = x 1 := Fin.snoc_castSucc (α := fun _ => ℝ) 0 x 1
  change (cubic (include7 x)).coeff (0 : Fin 4).val = _
  rw [coeff_cubic]
  simp [coords,h₀,h₁,low]

theorem cubic_pair : WitnessPair Colbrook.family := by
  apply pair_witness (pairIndex (0 : Fin 6)) low low_surj
  intro x y j
  have he : outputs Colbrook.family x y = Colbrook.bilinear x y := by
    funext a
    exact matrices_apply symmetric (fun _ _ _ => by simp [bilinear,add_mul])
      (fun _ _ _ => by simp [bilinear]) x y a
  rw [he]
  change (let k := finProdFinEquiv.symm (finProdFinEquiv ((0 : Fin 6),j))
          if k.2 = 0 then (complexOut (encode x * encode y) k.1).re
          else (complexOut (encode x * encode y) k.1).im) = _
  rw [Equiv.symm_apply_apply]
  simp [complexOut,Polynomial.mul_coeff_zero,low_coeff]

end Cubic

section Quintics
open FR11.Quintic

def high : Fan.Vec 11 →ₗ[ℝ] ℂ where
  toFun x := (x 8 : ℂ) + Complex.I * x 9
  map_add' x y := by simp; ring
  map_smul' a x := by simp [Complex.real_smul]; ring

theorem high_surj : Function.Surjective high := by
  intro z
  exact ⟨![0,0,0,0,0,0,0,0,z.re,z.im,0],by simp [high,mul_comm Complex.I]⟩

theorem high_coeff (c : ℂ) (s : ℝ) (x : Fan.Vec 11) : enc c s (pad x) 5 = high x := by
  have h₀ : pad x 8 = x 8 := Fin.snoc_castSucc (α := fun _ => ℝ) 0 x 8
  have h₁ : pad x 9 = x 9 := Fin.snoc_castSucc (α := fun _ => ℝ) 0 x 9
  change ((pad x 8 : ℂ) + Complex.I * pad x 9) = _
  rw [h₀,h₁]
  rfl

theorem quintic_pair (c : ℂ) (s : ℝ) : WitnessPair (matrices (hyper c s)) := by
  apply pair_witness (pairIndex (9 : Fin 10)) high high_surj
  intro x y j
  have he : outputs (matrices (hyper c s)) x y = hyper c s x y := by
    funext a
    apply matrices_apply
    · intro u v; unfold hyper; rw [Quintic.symm]
    · intro u v w; simp [hyper,Quintic.add]
    · intro r u v; simp [hyper,Quintic.smul]
  rw [he]
  change (let k := finProdFinEquiv.symm (finProdFinEquiv ((9 : Fin 10),j))
          if k.2 = 0 then (out s (enc c s (pad x)) (enc c s (pad y)) k.1).re
          else (out s (enc c s (pad x)) (enc c s (pad y)) k.1).im) = _
  rw [Equiv.symm_apply_apply]
  change (if j = 0 then (enc c s (pad x) 5 * enc c s (pad y) 5).re
    else (enc c s (pad x) 5 * enc c s (pad y) 5).im) = _
  rw [high_coeff,high_coeff]

theorem quintic_upper : ∃ A : Family ℝ 11 20, (∀ j, (A j).IsHermitian) ∧
    Retrieves A ∧ WitnessPair A := by
  obtain ⟨c,s,hw⟩ := exists_works
  have hs : ∀ x y, hyper c s x y = hyper c s y x :=
    fun x y => by unfold hyper; rw [Quintic.symm]
  refine ⟨_,matrices_hermitian hs,?_,quintic_pair c s⟩
  apply matrices_retrieves hs
  · intro x y z; simp [hyper,Quintic.add]
  · intro r x y; simp [hyper,Quintic.smul]
  · intro x y h
    have he (x : R 11) : pad x 11 = 0 := Fin.snoc_last (α := fun _ => ℝ) 0 x
    have hz (x : R 11) (h : pad x = 0) : x = 0 := by
      funext i
      simpa [pad] using congrFun h i.castSucc
    exact (hw.zero _ _ h (by simp [he])).imp (hz x) (hz y)

end Quintics

def restricted (d m : ℕ) : Prop :=
  ∃ A : Family ℝ d m, (∀ j, (A j).IsHermitian) ∧ Retrieves A ∧ CommonKernel A (d-2) 2

theorem seven_sharp : IsLeast {m | restricted 7 m} 12 := by
  refine ⟨⟨_,Colbrook.hermitian,Colbrook.retrieves,cubic_pair.common⟩,?_⟩
  rintro m ⟨A,hA,h,hc⟩
  exact common_kernel_bound (r := 4) hA h (by decide) hc 1 rfl

theorem eleven_sharp : IsLeast {m | restricted 11 m} 20 := by
  obtain ⟨A,hA,h,hp⟩ := quintic_upper
  refine ⟨⟨A,hA,h,hp.common⟩,?_⟩
  rintro m ⟨A,hA,h,hc⟩
  exact common_kernel_bound (r := 8) hA h (by decide) hc 2 rfl

#print axioms cubic_pair
#print axioms quintic_pair
#print axioms seven_sharp
#print axioms eleven_sharp

end FR11.Fan
