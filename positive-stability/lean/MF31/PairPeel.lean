module

public import MF31.Extended
public import MF31.Double
public import MF31.RootCount
public import MF31.Parity
import all MF31.GenBlock
import all MF31.Deletion
import all MF31.Spectral

/-!
# Removing conjugate pairs with multiplicity

The induction is on the number of pairs. The real quotient need not be a
principal submatrix or a P-matrix. Only the exclusion of roots on the
imaginary axis and on the positive real axis passes to the quotient.
-/

@[expose] public section
namespace MF31.Cube
open Polynomial Matrix Spectral Deletion ComplexConjugate
noncomputable section

variable {n : ℕ}
local notation "Mat" n => Matrix (Fin n) (Fin n) ℝ

/-- Number of eigenvalues in the closed left half-plane, counted with
algebraic multiplicity via the reflected characteristic polynomial. -/
def badCount (A : Mat n) : ℕ :=
  (((-A).charpoly.map (algebraMap ℝ ℂ)).roots.filter (fun z => 0 ≤ z.re)).card

theorem badCount_eq (A : Mat n) {ι : Type} [Fintype ι] (v : ι → ℂ)
    (hv : ∀ z : ℂ, aeval z (-A).charpoly = ∏ i, (z - v i)) :
    badCount A = (Finset.univ.filter (fun i => 0 ≤ (v i).re)).card := by
  have he : (-A).charpoly.map (algebraMap ℝ ℂ) = ∏ i, (X - C (v i)) := by
    apply Polynomial.funext
    intro z
    rw [eval_map_algebraMap,hv,eval_prod]
    simp
  have hh : (∏ i, (X - C (v i))).roots = Finset.univ.val.map v := by
    have h := roots_multiset_prod_X_sub_C (Finset.univ.val.map v)
    rw [Multiset.map_map] at h
    exact h
  rw [badCount, he, hh, Multiset.filter_map, Multiset.card_map]
  rfl

private def Regular (A : Mat n) : Prop :=
  ∀ z : ℂ, 0 ≤ z.re → aeval z (-A).charpoly = 0 → 0 < z.re ∧ z.im ≠ 0

private theorem badCount_le (A : Mat n) : badCount A ≤ n := by
  obtain ⟨v,hv⟩ := Angular.matrix_split A
  rw [badCount_eq A v hv]
  exact (Finset.card_filter_le _ _).trans (by simp)

private theorem root_of_pos (A : Mat n) (h : 0 < badCount A) :
    ∃ z : ℂ, 0 ≤ z.re ∧ aeval z (-A).charpoly = 0 := by
  obtain ⟨v,hv⟩ := Angular.matrix_split A
  rw [badCount_eq A v hv] at h
  obtain ⟨i,hi⟩ := Finset.card_pos.mp h
  refine ⟨v i,(Finset.mem_filter.mp hi).2,?_⟩
  rw [hv]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _)

private theorem two_le (A : Mat n) (hr : Regular A) (h : 0 < badCount A) :
    2 ≤ badCount A := by
  obtain ⟨z,hx,hz⟩ := root_of_pos A h
  have hy := (hr z hx hz).2
  have hc := Block.conj_root A z hz
  obtain ⟨v,hv⟩ := Angular.matrix_split A
  rw [badCount_eq A v hv]
  rw [hv,Finset.prod_eq_zero_iff] at hz hc
  obtain ⟨i,hi,hvi⟩ := hz
  obtain ⟨j,hj,hvj⟩ := hc
  have ei := (sub_eq_zero.mp hvi).symm
  have ej := (sub_eq_zero.mp hvj).symm
  refine Finset.one_lt_card.mpr ⟨i, Finset.mem_filter.mpr ⟨hi,by simpa [ei]⟩,
    j, Finset.mem_filter.mpr ⟨hj,by simpa [ej]⟩, ?_⟩
  intro he
  rw [he,ej] at ei
  exact hy (Complex.conj_eq_iff_im.mp ei)

theorem stable_of_badCount_zero (A : Mat n) (h : badCount A = 0) : Stable A := by
  by_contra hs
  obtain ⟨z,hx,hz⟩ := bad_root hs
  obtain ⟨v,hv⟩ := Angular.matrix_split A
  rw [← eval_shift,hv,Finset.prod_eq_zero_iff] at hz
  obtain ⟨i,hi,hvi⟩ := hz
  rw [badCount_eq A v hv] at h
  apply (Finset.card_pos.mpr _).ne h.symm
  exact ⟨i,Finset.mem_filter.mpr ⟨hi,by rwa [← sub_eq_zero.mp hvi]⟩⟩

private theorem peel {m : ℕ} (A : Mat (m+2)) (hr : Regular A) (h : 0 < badCount A) :
    ∃ (x y : ℝ) (S : Matrix (Fin (m+2)) (Fin 2 ⊕ Fin m) ℝ)
      (T : Matrix (Fin 2 ⊕ Fin m) (Fin (m+2)) ℝ)
      (U : Matrix (Fin 2) (Fin m) ℝ) (B : Mat m),
      0 < x ∧ y ≠ 0 ∧ S*T = 1 ∧ T*S = 1 ∧
      T*A*S = fromBlocks !![-x,-y;y,-x] U 0 B ∧ Regular B ∧
      badCount A = 2 + badCount B := by
  obtain ⟨z,hx,hz⟩ := root_of_pos A h
  obtain ⟨hx',hy⟩ := hr z hx hz
  have hz' : aeval ((z.re:ℂ)+Complex.I*z.im) (-A).charpoly = 0 := by
    rw [mul_comm Complex.I, Complex.re_add_im, hz]
  obtain ⟨S,T,U,B,hst,hts,hblk⟩ := Block.blocks A z.re z.im hy hz'
  have hc := Block.char_block A z.re z.im S T U B hst hblk
  refine ⟨z.re,z.im,S,T,U,B,hx',hy,hst,hts,hblk,?_,?_⟩
  · exact fun w hw hw' => hr w hw (by rw [hc,map_mul,hw',mul_zero])
  obtain ⟨v,hv⟩ := Angular.matrix_split B
  let u : Fin 2 ⊕ Fin m → ℂ :=
    Sum.elim ![(z.re:ℂ)+Complex.I*z.im, (z.re:ℂ)-Complex.I*z.im] v
  have hu (w : ℂ) : aeval w (-A).charpoly = ∏ i, (w - u i) := by
    rw [hc, map_mul, hv, Fintype.prod_sum_type, Fin.prod_univ_two]
    congr 1
    rw [eval_shift]
    simp [shift, det_fin_two, RingHom.mapMatrix_apply, u]
    linear_combination (z.im:ℂ)^2 * Complex.I_sq
  rw [badCount_eq A u hu, badCount_eq B v hv, Finset.card_filter, Finset.card_filter,
    Fintype.sum_sum_type, Fin.sum_univ_two]
  simp [u,hx,-Finset.sum_boole]
  rfl

private theorem even_count (A : Mat n) (hr : Regular A) : 2 ∣ badCount A := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hh : badCount A = 0
    · simp [hh]
    have h₀ := Nat.pos_of_ne_zero hh
    have hn := (two_le A hr h₀).trans (badCount_le A)
    match n with
    | 0 | 1 => omega
    | m+2 =>
      obtain ⟨_,_,_,_,_,B,_,_,_,_,_,hr',he⟩ := peel A hr h₀
      rw [he]
      exact dvd_add (dvd_refl 2) (ih m (by omega) B hr')

private theorem extends_four (A : Mat n) (hr : Regular A) (k : ℕ)
    (hk : badCount A = 4*k) : Extends A := by
  induction k generalizing n with
  | zero => exact stable_extends A (stable_of_badCount_zero A (by omega))
  | succ k ih =>
    have hn := badCount_le A
    match n with
    | 0 | 1 | 2 | 3 => omega
    | m+4 =>
      obtain ⟨x,y,S,T,U,B,hx,hy,hst,hts,he,hb,h₁⟩ := peel A hr (by omega)
      obtain ⟨x',y',S',T',U',C,hx',hy',hst',hts',he',hc,h₂⟩ := peel B hb (by omega)
      exact double_extends A x y hx hy S T U B hst hts he x' y' hx' hy' S' T' U' C
        hst' hts' he' (ih C hc (by omega))

/-- A P²-matrix has an even number of bad conjugate pairs, with multiplicities. -/
theorem four_dvd_badCount (A : Mat n) (h : IsP2 A) : 4 ∣ badCount A := by
  have hr : Regular A := Block.off_cut A h
  have hh := even_count A hr
  by_contra h₀
  have hn := badCount_le A
  match n with
  | 0 | 1 => omega
  | m+2 =>
    obtain ⟨x,y,S,T,U,B,hx,hy,hst,hts,he,hb,h₁⟩ := peel A hr (by omega)
    have h₂ : 4 ∣ badCount B := by omega
    obtain ⟨k,hk⟩ := h₂
    have h₃ := extends_four B hb k hk
    obtain ⟨F,hF⟩ := witness_of_extended A h x y hx hy S T U B hst hts he h₃
    exact no_witness hF

/-- The parity restriction in any enumeration of the reflected roots. -/
theorem four_dvd_count (A : Mat n) (h : IsP2 A) {ι : Type} [Fintype ι] (v : ι → ℂ)
    (hv : ∀ z : ℂ, aeval z (-A).charpoly = ∏ i, (z - v i)) :
    4 ∣ (Finset.univ.filter (fun i => 0 ≤ (v i).re)).card := by
  rw [← badCount_eq A v hv]
  exact four_dvd_badCount A h

end
end MF31.Cube

#print axioms MF31.Cube.four_dvd_badCount
#print axioms MF31.Cube.four_dvd_count
