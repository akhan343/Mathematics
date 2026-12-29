module

public import RA17.Six.Binary

/-!
# A 17-parameter pencil in real size six

Real variables 0 and 1 specify the first two diagonal entries of a
traceless Hermitian matrix. Variables 2 through 7 give the three
upper-triangular off-diagonal entries, and 8 supplies an imaginary
scalar shift. The final eight variables describe the antilinear part.
-/

@[expose] public section
noncomputable section

namespace RA17.Six
open Matrix Complex
open scoped ComplexConjugate

abbrev Params := Fin 17 → ℝ

def entry (u : Params) (i j : Fin 17) : ℂ := ⟨u i,u j⟩

def herm (u : Params) : CMat :=
  !![ (u 0:ℂ),        entry u 2 3,         entry u 4 5;
     conj (entry u 2 3),   (u 1:ℂ),         entry u 6 7;
     conj (entry u 4 5), conj (entry u 6 7),     -(u 0:ℂ)-u 1 ]

def linearPart (u : Params) : CMat := herm u + ((u 8:ℂ) * I) • (1:CMat)
def antiPart (u : Params) : CMat :=
  antilin (entry u 9 10) (entry u 11 12) (entry u 13 14) (entry u 15 16)

lemma herm_sym (u : Params) : (herm u).IsHermitian := by
  rw [IsHermitian]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [herm]

lemma entry_add (u v : Params) (i j : Fin 17) :
    entry (u + v) i j = entry u i j + entry v i j := by rfl

lemma entry_smul (a : ℝ) (u : Params) (i j : Fin 17) :
    entry (a • u) i j = (a:ℂ) * entry u i j := by
  apply Complex.ext <;> simp [entry]

lemma linearPart_add (u v : Params) :
    linearPart (u+v) = linearPart u + linearPart v := by
  have hh : herm (u+v) = herm u + herm v := by
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> simp [herm, entry_add]; ring
  simp only [linearPart,hh,Pi.add_apply,Complex.ofReal_add,add_mul,add_smul]
  abel

lemma linearPart_smul (a : ℝ) (u : Params) :
    linearPart (a • u) = a • linearPart u := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [linearPart,herm,entry_smul,Complex.real_smul] <;> ring

lemma antiPart_add (u v : Params) :
    antiPart (u + v) = antiPart u + antiPart v := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [antiPart,antilin,entry_add] <;> ring

lemma antiPart_smul (a : ℝ) (u : Params) :
    antiPart (a • u) = a • antiPart u := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [antiPart,antilin,entry_smul,Complex.real_smul] <;> ring

def pencil : Params →ₗ[ℝ] Mat 6 where
  toFun u := realForm (linearPart u) (antiPart u)
  map_add' u v := by rw [linearPart_add,antiPart_add,realForm_add]
  map_smul' a u := by rw [linearPart_smul,antiPart_smul,realForm_smul]; rfl

theorem herm_zero_params (u : Params)
    (h1 : 0 ≤ (principal (herm u) 1 2).det.re)
    (h2 : 0 ≤ (principal (herm u) 2 0).det.re)
    (h3 : 0 ≤ (principal (herm u) 0 1).det.re) :
    ∀ i : Fin 17, i.val < 8 → u i = 0 := by
  simp only [det_fin_two, principal, submatrix_apply] at h1 h2 h3
  simp [herm,entry] at h1 h2 h3
  have he : u 0 ^2 + u 1 ^2 + (u 0+u 1)^2 + 2*(u 2^2 + u 3^2 + u 4^2 + u 5^2 +
      u 6^2 + u 7^2) ≤ 0 := by linarith
  have hz : u 0 = 0 ∧ u 1 = 0 ∧ u 2 = 0 ∧ u 3 = 0 ∧ u 4 = 0 ∧
      u 5 = 0 ∧ u 6 = 0 ∧ u 7 = 0 := by
    have sq (i : Fin 17) : 0 ≤ u i^2 := sq_nonneg _
    have hs := sq_nonneg (u 0+u 1)
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
    all_goals
      apply sq_eq_zero_iff.mp
      apply le_antisymm _ (sq _)
      linarith only [he,hs,sq 0,sq 1,sq 2,sq 3,sq 4,sq 5,sq 6,sq 7]
  intro i hi
  fin_cases i <;> simp at hi <;> grind

#print axioms pencil
#print axioms herm_zero_params
end RA17.Six
