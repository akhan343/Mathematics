module
public import SP03.PlaneTable

/-! Reduction of the Gaussian coefficient ring and checks on the active matrices. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Gauge.Plane
open Matrix


open PrimeFiber

theorem residue_extension (g : Fp →+* k 103) :
    ∃ h : Quad →+* k 103, ∀ x : Fp, h (algebraMap Fp Quad x)=g x := by
  obtain ⟨t,l⟩ := IsAlgClosed.exists_pow_nat_eq (-1:ℂ_[103]) (n:=2) (by decide)
  have z : ‖t‖ ≤ 1 := by
    have v := congrArg norm l
    rw [norm_pow,norm_neg,norm_one] at v
    nlinarith
  let a : O 103 := ⟨t,(mem_iff _).mpr z⟩
  have b : a*a= -1 := Subtype.ext ((sq t).symm.trans l)
  let _ := g.toAlgebra
  have b' : red 103 a * red 103 a = (-1:Fp) • (1:k 103)+(0:Fp) • (red 103 a) := by
    rw [← map_mul,b,map_neg,map_one,neg_smul,one_smul,zero_smul,add_zero]
  let f : Quad →ₐ[Fp] k 103 := QuadraticAlgebra.lift ⟨_,b'⟩
  exact ⟨f.toRingHom,f.commutes⟩

variable {m n : ℕ}
def active (x : State m Quad) (i : Idx m) := fstA x i 0 ≠ 0 ∨ fstA x i 1 ≠ 0
def guard (p : Pair Quad) : Bool :=
  decide (p 2=0) && decide (p 0 * p 1 ≠ 0) && decide (p 0*p 1-p 3*p 3 ≠ 0)
def valid (x : State m Quad) : Bool :=
  guard (left x) && guard (right x) &&
    testFin m (fun i => decide (fstA x (.inl i) 0 ≠ 0 ∨ fstA x (.inl i) 1 ≠ 0 ∨
      fstA x (.inr i) 0 ≠ 0 ∨ fstA x (.inr i) 1 ≠ 0)) &&
    testFin 2 (fun i => testFin 2 (fun j => decide (small (fstA x) (fstA x) i j =
      if i=j then 1 else 0))) &&
    decide (small (sndB x) (sndB x) 0 0 * small (sndB x) (sndB x) 1 1 -
      small (sndB x) (sndB x) 0 1 * small (sndB x) (sndB x) 1 0 ≠ 0)

def entry (x : State m Quad) (i j : Idx m) :=
  fstA x i 0 * sndB x j 0 + fstA x i 1 * sndB x j 1
theorem entry_ok (x : State m Quad) (i j : Idx m) : entry x i j=Z x i j := by
  simp [Z,Matrix.mul_apply,Fin.sum_univ_two,entry]
def same (x y : State m Quad) : Bool :=
  idxTest (fun i => idxTest fun j => decide (entry x i j=entry y i j))
theorem same_of {x y : State m Quad} (e : Z x=Z y) : same x y=true := by
  have v {n : ℕ} (p : Fin n → Bool) (h : ∀ i, p i=true) : testFin n p=true := by
    induction n with
    | zero => rfl
    | succ n ih => rw [testFin,h,ih _ (fun _ => h _)]; rfl
  have w (p : Idx m → Bool) (h : ∀ i, p i=true) : idxTest p=true := by
    rw [idxTest,v _ (fun _ => h _),v _ (fun _ => h _)]; rfl
  apply w
  intro i
  apply w
  intro j
  simp [entry_ok,e]

def distinct (X : Fin n → State m Quad) : Bool :=
  testFin n fun i => testFin n fun j => (decide (i=j) || !(same (X i) (X j)))
theorem distinct_ok {X : Fin n → State m Quad} (h : distinct X=true) :
    Function.Injective (fun i => Z (X i)) := by
  intro i j e
  have q := testFin_ok (testFin_ok h i) j
  simpa [same_of e] using q

theorem valid_ok {x : State m Quad} (h : valid x=true) :
    guard (left x)=true ∧ guard (right x)=true ∧
    (∀ i, active x (.inl i) ∨ active x (.inr i)) ∧
    (fstA x)ᵀ * fstA x=1 ∧ ((sndB x)ᵀ*sndB x).det≠0 := by
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at h
  refine ⟨h.1.1.1.1,h.1.1.1.2,fun i => ?_,?_,?_⟩
  · simpa [active,or_assoc] using testFin_ok h.1.1.2 i
  · apply Matrix.ext; intro i j
    simpa [small_eq,Matrix.one_apply] using testFin_ok (testFin_ok h.1.2 i) j
  · simpa [small_eq,Matrix.det_fin_two] using h.2

end SP03.Series.Gauge.Plane
end

