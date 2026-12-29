module
public import FR11.QuinticCompact
public import FR11.Basic

/-!
# The twisted product on complex quintics
-/

@[expose] public section
noncomputable section
namespace FR11.Quintic

open Complex Polynomial
open scoped ComplexConjugate

set_option maxHeartbeats 3000000

abbrev R (d : ℕ) := Fin d → ℝ

def coords (c : ℂ) (s : ℝ) (x : R 12) : V :=
  ![x 0+I*x 1, x 2+I*x 3,
    (x 10+I*x 11)/c - (s:ℂ)^3*(x 0+I*x 1) - (s:ℂ)^2*(x 6+I*x 7) - (s:ℂ)*(x 8+I*x 9),
    x 4+I*x 5, x 6+I*x 7, x 8+I*x 9]

theorem coords_L {c : ℂ} (hc : c ≠ 0) (s : ℝ) (x : R 12) :
    L c s (coords c s x) = x 10+I*x 11 := by
  simp [L,coords]
  field_simp
  ring

theorem coords_zero {c : ℂ} (hc : c ≠ 0) {s : ℝ} {x : R 12}
    (h : coords c s x = 0) : x = 0 := by
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h3 := congrFun h 3
  have h4 := congrFun h 4
  have h5 := congrFun h 5
  have h6 := coords_L hc s x
  simp [coords,Complex.ext_iff] at h0 h1 h3 h4 h5
  rw [h] at h6
  simp [L,Complex.ext_iff] at h6
  have ht := h6.1.symm
  have hu := h6.2.symm
  funext i
  fin_cases i
  · exact h0.1
  · exact h0.2
  · exact h1.1
  · exact h1.2
  · exact h3.1
  · exact h3.2
  · exact h4.1
  · exact h4.2
  · exact h5.1
  · exact h5.2
  · exact ht
  · exact hu

def enc (c : ℂ) (s : ℝ) : R 12 →ₗ[ℝ] V where
  toFun := coords c s
  map_add' x y := by funext i; fin_cases i <;> simp [coords] <;> ring
  map_smul' r x := by funext i; fin_cases i <;> simp [coords, Complex.real_smul] <;> ring

def flat : Out →ₗ[ℝ] R 20 where
  toFun z j :=
    let k : Fin 10 × Fin 2 := finProdFinEquiv.symm j
    if k.2 = 0 then (z k.1).re else (z k.1).im
  map_add' x y := by funext i; dsimp; split_ifs <;> simp
  map_smul' r x := by funext i; dsimp; split_ifs <;> simp

theorem flat_zero (x : Out) (h : flat x = 0) : x = 0 := by
  funext i
  have e (k : Fin 2) : (if k = 0 then (x i).re else (x i).im) = 0 := by
    simpa [flat] using congrFun h (finProdFinEquiv (i,k))
  exact Complex.ext (by simpa using e 0) (by simpa using e 1)

def extra (c : ℂ) (s : ℝ) (x y : R 12) : R 21 :=
  Fin.snoc (flat (out s (enc c s x) (enc c s y))) (x 10 * y 11 + x 11 * y 10)

def pad : R 11 →ₗ[ℝ] R 12 where
  toFun x := Fin.snoc x 0
  map_add' x y := by
    funext i
    cases i using Fin.lastCases <;> simp only [Pi.add_apply,Fin.snoc_last,Fin.snoc_castSucc]
    simp
  map_smul' a x := by
    funext i
    cases i using Fin.lastCases <;> simp only [Pi.smul_apply,Fin.snoc_last,Fin.snoc_castSucc] <;> simp

def hyper (c : ℂ) (s : ℝ) (x y : R 11) : R 20 :=
  flat (out s (enc c s (pad x)) (enc c s (pad y)))

variable {c : ℂ} {s : ℝ}

theorem Works.zero (hw : Works c s) (x y : R 12)
    (h : flat (out s (enc c s x) (enc c s y)) = 0)
    (he : x 10 * y 11 + x 11 * y 10 = 0) : x = 0 ∨ y = 0 := by
  have hl : (L c s (enc c s x)*L c s (enc c s y)).im = 0 := by
    change (L c s (coords c s x)*L c s (coords c s y)).im = 0
    rw [coords_L hw.1,coords_L hw.1]
    simpa using he
  exact (hw.2 _ _ (flat_zero _ h) hl).imp (coords_zero hw.1) (coords_zero hw.1)

theorem Works.eleven (hw : Works c s) : Feasible ℝ 11 20 := by
  apply feasible_of_bilinear (B := hyper c s)
  · intro x y; unfold hyper; rw [symm]
  · intro x y z; simp [hyper,add]
  · intro r x y; simp [hyper,smul]
  · intro x y h
    have he (x : R 11) : pad x 11 = 0 := Fin.snoc_last (α := fun _ => ℝ) 0 x
    have hz (x : R 11) (h : pad x = 0) : x = 0 := by
      funext i
      simpa [pad] using congrFun h i.castSucc
    exact (hw.zero _ _ h (by simp [he])).imp (hz x) (hz y)

theorem Works.twelve (hw : Works c s) : Feasible ℝ 12 21 := by
  apply feasible_of_bilinear (B := extra c s)
  · intro x y; unfold extra; rw [symm]; congr 1; ring
  · intro x y z
    funext i
    cases i using Fin.lastCases <;> simp only [extra,Pi.add_apply,Fin.snoc_last,Fin.snoc_castSucc] <;> (try simp [add])
    ring
  · intro r x y
    funext i
    cases i using Fin.lastCases <;> simp only [extra,Pi.smul_apply,Fin.snoc_last,Fin.snoc_castSucc] <;> simp [smul]
    ring
  · intro x y h
    apply hw.zero
    · funext i; simpa [extra] using congrFun h i.castSucc
    · simpa only [extra,Fin.snoc_last,Pi.zero_apply] using congrFun h (Fin.last 20)

theorem eleven : minimum ℝ 11 ≤ 20 := by
  obtain ⟨c,s,h⟩ := exists_works
  exact minimum_le h.eleven

theorem twelve : minimum ℝ 12 ≤ 21 := by
  obtain ⟨c,s,h⟩ := exists_works
  exact minimum_le h.twelve

#print axioms eleven
#print axioms twelve
end FR11.Quintic
