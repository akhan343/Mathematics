module
public import SP03.CentralUniversal

/-! Initial equations in the directions transverse to a coordinate subspace. -/
@[expose] public section
noncomputable section
namespace SP03.Series
open Polynomial
variable {m d r : ℕ}

abbrev Mask (m : ℕ) := Entry m → Bool

def overlay (k : Mask m) (U V : ComplexMat m) : ComplexMat m :=
  matrixOf fun i => if k i then flat U i else flat V i

def scaleAway (k : Mask m) (t : ℂ) (U : ComplexMat m) :=
  overlay k U (t • U)

def supported (k : Mask m) (U : ComplexMat m) :=
  ∀ i, k i = false → flat U i = 0

theorem overlay_poly (k : Mask m) {P Q : ℂ → ComplexMat m} (p : PolyMat P) (q : PolyMat Q) :
    PolyMat fun t => overlay k (P t) (Q t) := by
  intro i j
  change PolyFn fun t => if k (i,j) then P t i j else Q t i j
  split
  · exact p i j
  · exact q i j

theorem scale_one (k : Mask m) (U : ComplexMat m) : scaleAway k 1 U = U := by
  ext i j
  change (if k (i,j) then U i j else (1:ℂ)*U i j) = _
  simp

theorem scale_overlay {k : Mask m} {U : ComplexMat m} (h : supported k U)
    (t : ℂ) (V : ComplexMat m) :
    scaleAway k t (overlay k (U+t • V) V) = U+t • V := by
  ext i j
  cases e : k (i,j)
  · have a : U i j = 0 := h (i,j) e
    simp [scaleAway,overlay,matrixOf,flat,e,a]
  · simp [scaleAway,overlay,matrixOf,flat,e]

abbrev atData (U : ComplexMat m) := (MvPolynomial.aeval (flat U) :
    DataPoly m →ₐ[ℚ] ℂ).toRingHom

theorem scale_polynomial (k : Mask m) (p : DataPoly m) :
    ∃ b : Polynomial (DataPoly m), ∀ U t,
      b.eval₂ (atData U) t = MvPolynomial.aeval (flat (scaleAway k t U)) p := by
  induction p using MvPolynomial.induction_on with
  | C c => exact ⟨C (MvPolynomial.C c),fun U t => by simp [atData]⟩
  | add p q hp hq =>
    obtain ⟨b,h⟩ := hp
    obtain ⟨a,l⟩ := hq
    exact ⟨b+a,fun U t => by rw [eval₂_add,h,l,map_add]⟩
  | mul_X p i hp =>
    obtain ⟨b,h⟩ := hp
    refine ⟨b * (if k i then 1 else X) * C (MvPolynomial.X i), fun U t => ?_⟩
    rw [eval₂_mul,eval₂_mul,h,eval₂_C,map_mul,MvPolynomial.aeval_X]
    cases i
    simp [scaleAway,overlay,matrixOf,flat,atData]
    split <;> simp [*]
    ring

abbrev Transverse (m d : ℕ) := Fin (d+1) → Polynomial (DataPoly m)
def restricts (k : Mask m) (r : ℕ) (A : Transverse m d) :=
  ∀ (t : ℂ), t ≠ 0 → ∀ U Z, central (scaleAway k t U) Z → Z.rank = r →
    (∑ i, (A i).eval₂ (atData U) t * value (scaleAway k t U) Z ^ i.val) = 0

theorem transverse_primitive {k : Mask m} {A : Transverse m d} (h : restricts k r A)
    (j : Fin (d+1)) (n : A j ≠ 0) :
    ∃ B : Transverse m d, restricts k r B ∧ ∃ i, (B i).coeff 0 ≠ 0 := by
  suffices ∀ l (A : Transverse m d), (A j).natDegree ≤ l → restricts k r A → A j ≠ 0 →
      ∃ B : Transverse m d, restricts k r B ∧ ∃ i, (B i).coeff 0 ≠ 0 from this _ A le_rfl h n
  intro l
  induction l using Nat.strong_induction_on with
  | ind l ih =>
    intro A b e q
    by_cases z : ∃ i, (A i).coeff 0 ≠ 0
    · exact ⟨A,e,z⟩
    push Not at z
    choose B g using fun i => X_dvd_iff.mpr (z i)
    have nj : B j ≠ 0 := fun w => q (by rw [g,w,mul_zero])
    rw [g,natDegree_X_mul nj] at b
    refine ih (B j).natDegree b B le_rfl ?_ nj
    intro t nt U Z c u
    have eq := e t nt U Z c u
    simp only [g,eval₂_mul,eval₂_X,mul_assoc,← Finset.mul_sum] at eq
    exact (mul_eq_zero.mp eq).resolve_left nt

theorem transverse_equation (k : Mask m) (h : r ≤ m) :
    ∃ B : Transverse m (centreCount m r), restricts k r B ∧ ∃ i, (B i).coeff 0 ≠ 0 := by
  obtain ⟨a,n,e⟩ := universal_table h
  choose A s using fun i => scale_polynomial k (a i)
  apply transverse_primitive (A:=A) _ (Fin.last _)
  · intro z
    obtain ⟨U,l,_⟩ := witnesses m
    have w := s (Fin.last _) U 1
    rw [z,eval₂_zero,scale_one] at w
    exact n (algebraicIndependent_iff.mp l _ w.symm)
  · intro t _ U Z c v
    simp only [s]
    exact e _ _ c v

theorem poly_eval₂_path {R : Type} [CommRing R] {φ : ℂ → R →+* ℂ}
    (h : ∀ a, PolyFn fun t => φ t a) (p : Polynomial R) :
    PolyFn fun t => p.eval₂ (φ t) t := by
  induction p using Polynomial.induction_on with
  | C c => simp only [eval₂_C]; exact h c
  | add p q hp hq => simp only [eval₂_add]; exact hp.add hq
  | monomial n c ih =>
    simp only [pow_succ,← mul_assoc,eval₂_mul,eval₂_X] at *
    exact ih.mul .var

def along (U Z D : ComplexMat m) (r : ℕ) :=
  ∃ P Q : ℂ → ComplexMat m, PolyMat P ∧ PolyMat Q ∧ P 0 = D ∧ Q 0 = Z ∧
    ∀ t, central (U+t • P t) (Q t) ∧ (Q t).rank = r

theorem initial_table (k : Mask m) (h : r ≤ m) :
    ∃ b : Table m (centreCount m r), (∃ i, b i ≠ 0) ∧
      ∀ U Z D, supported k U → along U Z D r →
        readTable b (overlay k U D) (value U Z) = 0 := by
  obtain ⟨A,e,n⟩ := transverse_equation k h
  refine ⟨fun i => (A i).coeff 0,n,?_⟩
  rintro U Z D u ⟨P,Q,p,q,p₀,q₀,c⟩
  let T := fun t : ℂ => U+t • P t
  let W := fun t => overlay k (T t) (P t)
  have a : PolyMat T := (PolyMat.const U).add (PolyMat.smul .var p)
  have b : PolyMat W := overlay_poly k a p
  have j (x) : PolyFn fun t => atData (W t) x :=
    poly_aeval (u:=fun t => flat (W t)) (fun i => b i.1 i.2) x
  have l : PolyFn fun t => ∑ i, (A i).eval₂ (atData (W t)) t * value (T t) (Q t)^i.val :=
    PolyFn.sum fun i => (poly_eval₂_path (φ:=fun t => atData (W t)) j (A i)).mul
      ((a.objective q).power i.val)
  have o := l.fill (fun t nt => by
    have eq : scaleAway k t (W t) = T t := scale_overlay u t _
    have ct : central (scaleAway k t (W t)) (Q t) := eq.symm ▸ (c t).1
    simpa only [eq] using e t nt (W t) (Q t) ct (c t).2)
  simp only [eval₂_at_zero,W,T,zero_smul,add_zero,p₀,q₀] at o
  exact o

end SP03.Series
end
