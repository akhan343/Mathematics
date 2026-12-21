module
public import SP03.FourTangent

/-! Simplicity for a solution with exactly four active coordinate pairs. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Gauge.Slice.Four
open Matrix
variable {m : ℕ} {R : Type} [CommRing R]

open TrivSqZeroExt
variable {n : Fin 4 → Idx m} {d : Idx m → ℂ} {p : V ℂ} {v : Idx m → V ℂ}

def Active (a b : ℂ) (p v : V ℂ) :=
  a ≠ 0 ∧ b ≠ 0 ∧ p 2*b+p 3*a*p 1 ≠ 0 ∧ v 0 ≠ 0

def Nice (n : Fin 4 → Idx m) (d : Idx m → ℂ) (p : V ℂ) (v : Idx m → V ℂ) :=
  (p 0 ≠ 0 ∧ p 1 ≠ 0 ∧ p 0 ≠ p 1) ∧
  (spanMat (v ∘ n)).det ≠ 0 ∧
  (∀ j, Active (d (n j)) (d (n j).swap) p (v (n j))) ∧
  ∀ i ∉ Set.range n, F (d i) (d i.swap) p ≠ 0

def Valid (d : Idx m → R) (p : V R) (v : Idx m → V R) :=
  (∀ i, Cell (d i) (d i.swap) p (v i)) ∧ Forms v=goal R

theorem row_zero : row (0 : V R)=0 := by
  funext i
  fin_cases i <;> simp [row]

theorem forms_on {w : Idx m → V R} (a : Function.Injective n)
    (h : ∀ i ∉ Set.range n, w i=0) :
    Forms w=∑ j, row (w (n j)) :=
  (Fintype.sum_of_injective n a _ _ (fun i t => by rw [h i t,row_zero]) (fun _ => rfl)).symm

theorem inactive (h : Nice n d p v) (u : Valid d p v) (i : Idx m) (k : i ∉ Set.range n) :
    v i=0 := (u.1 i).zero (isUnit_iff_ne_zero.mpr (h.2.2.2 i k))

theorem parallel {a b : ℂ} {x : V ℂ} {y : V Jet} (c : Cell a b p x)
    (u : Active a b p x) (t : Cell (liftC a) (liftC b) (liftC ∘ p) y)
    (w : base ∘ y=x) : ∃ z : Jet, z.fst=1 ∧ y=z • (liftC ∘ x) := by
  obtain ⟨i,j,k,l⟩ := u
  let z := y 0 * liftC ((x 0)⁻¹)
  refine ⟨z,?_,?_⟩
  · have g : (y 0).fst = x 0 := congrFun w 0
    rw [show z=_ from rfl,fst_mul,g]
    exact mul_inv_cancel₀ l
  · apply t.unique (c.lift.scale z) ((isUnit_iff_ne_zero.mpr i).map liftC)
      ((isUnit_iff_ne_zero.mpr j).map liftC)
    · simp only [Function.comp_apply,← map_mul,← map_add]
      exact (isUnit_iff_ne_zero.mpr k).map liftC
    · change y 0=y 0*liftC ((x 0)⁻¹)*liftC (x 0)
      rw [mul_assoc,← map_mul,inv_mul_cancel₀ l,map_one,mul_one]

theorem amplitudes {x : Fin 4 → V ℂ} {z : Fin 4 → Jet}
    (a : (spanMat x).det ≠ 0) (f : ∀ i, (z i).fst=1)
    (e : ∑ j, row (z j • (liftC ∘ x j))=∑ j, row (liftC ∘ x j)) :
    ∀ i, z i=1 := by
  let M := (spanMat x)ᵀ.map liftC
  have k : IsUnit M.det := by
    unfold M
    rw [← RingHom.mapMatrix_apply,← RingHom.map_det,det_transpose]
    exact (isUnit_iff_ne_zero.mpr a).map _
  have b : M *ᵥ (fun j => z j^2) = M *ᵥ (fun _ => 1) := by
    funext i
    have l := congrFun e i
    simp only [Finset.sum_apply,row_scale,row_map,Pi.smul_apply,smul_eq_mul,
      Function.comp_apply] at l
    simpa only [M,mulVec,dotProduct,Matrix.map_apply,transpose_apply,spanMat,
      of_apply,mul_one,one_mul,mul_comm] using l
  have r := congrArg (M⁻¹ *ᵥ ·) b
  simp only [mulVec_mulVec,nonsing_inv_mul _ k,one_mulVec] at r
  intro i
  have h := vanishing (x:=z i) (by rw [f]; exact one_ne_zero)
    (by rw [f,map_one,one_pow]; exact congrFun r i)
  rwa [f,map_one] at h

theorem fixed (a : Function.Injective n) (h : Nice n d p v) (u : Valid d p v)
    {q : V Jet} {w : Idx m → V Jet} (t : Valid (liftC ∘ d) q w)
    (f : base ∘ q=p) (l : ∀ i, base ∘ w i=v i) :
    q=liftC ∘ p ∧ ∀ i, w i=liftC ∘ v i := by
  have k := parameter_fixed (n:=n) (d:=d) (q:=q) (w:=w) t.1
    (by simp only [l]; exact isUnit_iff_ne_zero.mpr h.2.1)
  rw [f] at k
  subst q
  refine ⟨rfl,?_⟩
  have b (i) (r : i ∉ Set.range n) : w i=0 :=
    (t.1 i).zero (by rw [Function.comp_apply,Function.comp_apply,map_F]
                     exact (isUnit_iff_ne_zero.mpr (h.2.2.2 i r)).map _)
  choose z c e using fun j =>
    parallel (u.1 (n j)) (h.2.2.1 j) (t.1 (n j)) (l _)
  have y : ∀ j, z j=1 := by
    apply amplitudes (x:=v ∘ n) h.2.1 c
    have g := u.2
    rw [forms_on a (inactive h u)] at g
    have o := t.2
    rw [forms_on a b] at o
    simp only [Function.comp_apply,← e,o,row_map]
    funext i
    have m := congrArg liftC (congrFun g i)
    simp only [Finset.sum_apply,map_sum] at m
    simp only [Finset.sum_apply,Function.comp_apply,m]
    fin_cases i <;> simp [goal]
  intro i
  by_cases r : i ∈ Set.range n
  · obtain ⟨j,rfl⟩ := r
    rw [e,y,one_smul]
  · rw [b i r,inactive h u i r]
    exact funext fun _ => (map_zero liftC).symm

end SP03.Series.Gauge.Slice.Four
end
