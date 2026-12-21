module
public import SP03.PrimeHomogenize

/-! A polynomial test for graph identities by membership in the original
integer ideal after introducing one independent scaling variable. -/
@[expose] public section
noncomputable section
namespace SP03.PrimeFiber
open Matrix PrimeLift MvPolynomial
variable {m : ℕ} {K : Type} [Field K]


def formalZ (m : ℕ) : Mat m (Relation m) := of fun i j => X (.inr (some (i,j)))
def scaleVar (m : ℕ) : Relation m := X (.inr none)
def chartEval (m : ℕ) : Pol m (Base m) →+* Relation m :=
  eval₂Hom (embed m) (entries (formalZ m))

def Raw (q : Relation m) : Prop :=
  test q ((embed m).mapMatrix (universal m)) (scaleVar m) (scaleVar m • formalZ m) ∈
    Ideal.map (chartEval m) (ideal (universal m))

set_option maxHeartbeats 650000 in
theorem raw_valid {q : Relation m} (h : Raw q) : Valid q := by
  intro U Z r t _
  let f := eval₂Hom (Int.castRingHom ℂ) (entries U)
  let φ := eval₂Hom (Int.castRingHom ℂ) (point U t Z)
  have y : φ.mapMatrix (formalZ m) = Z := Matrix.ext fun i j =>
    eval₂Hom_X' (Int.castRingHom ℂ) (point U t Z) (.inr (some (i,j)))
  have x : φ.mapMatrix ((embed m).mapMatrix (universal m)) = U := by
    ext i j
    change φ (embed m (X (i,j))) = U i j
    rw [embed,eval₂Hom_X',show φ = _ from rfl,eval₂Hom_X']
    rfl
  have e : φ.comp (chartEval m) = (eval (entries Z)).comp (MvPolynomial.map f) := by
    apply RingHom.ext
    intro p
    simp only [RingHom.comp_apply]
    induction p using MvPolynomial.induction_on with
    | C c =>
      rw [chartEval,eval₂Hom_C,map_C,eval_C]
      have j : f.mapMatrix (universal m) = U := sub_generic U _
      have g := coefficient_test f t Z c
      rw [j] at g
      exact g
    | add a b ha hb => rw [map_add,map_add,ha,hb,map_add,map_add]
    | mul_X a j g =>
      rw [map_mul,map_mul,g,map_mul,map_mul,map_X,eval_X,chartEval,eval₂Hom_X']
      exact congrArg (_ * ·) (congrArg (fun M : ComplexMat m => entries M j) y)
  have z : eqs (f.mapMatrix (universal m)) Z=0 := by
    rw [show f.mapMatrix (universal m) = U from sub_generic U _]
    exact congrArg matrixOf ((full_zero (flat U) (flat Z)).mpr r)
  have sub : Ideal.map (chartEval m) (ideal (universal m)) ≤ RingHom.ker φ := by
    rw [Ideal.map_le_iff_le_comap]
    intro b hb
    change (φ.comp (chartEval m)) b = 0
    rw [e,RingHom.comp_apply]
    exact mem_zero z (by rw [← map_ideal]; exact Ideal.mem_map_of_mem _ hb)
  have b := RingHom.mem_ker.mp (sub h)
  rw [test_map,x,scale_map,y,show φ (scaleVar m) = t from eval₂Hom_X' (Int.castRingHom ℂ) (point U t Z) (.inr none)] at b
  exact b

theorem raw_lifted {i : Entry m} {n : ℕ} {d : Base m} {a : Fin n → Base m}
    (h : powerRow i d a ∈ ideal (universal m)) : Raw (lifted i d a) := by
  unfold Raw
  rw [evaluate]
  let t := scaleVar m
  let z := entries (formalZ m) i
  have g (j : Fin n) :
      embed m (a j) * entries (scaleVar m • formalZ m) i ^ j.val * scaleVar m ^ (n-j.val) =
        t^n * (embed m (a j) * z ^ j.val) := by
    change embed m (a j) * (t*z)^j.val * t^(n-j.val) = _
    rw [mul_pow,show embed m (a j) * (t ^ j.val * z ^ j.val) * t^(n-j.val) =
        t^j.val * t^(n-j.val) * (embed m (a j) * z ^ j.val) by ring,
      ← pow_add,Nat.add_sub_of_le j.isLt.le]
  simp_rw [g]
  rw [← Finset.mul_sum,show entries (scaleVar m • formalZ m) i=t*z from rfl,mul_pow,
    mul_left_comm (embed m d),← mul_add]
  apply Ideal.mul_mem_left
  have s := Ideal.mem_map_of_mem (chartEval m) h
  simp only [powerRow,chartEval,map_add,map_mul,map_pow,map_sum,eval₂Hom_X',eval₂Hom_C] at s
  exact s

variable {ι : Type}
def BoundaryTest (U : Mat m K) (q : ι → Relation m) : Prop :=
  (∀ i, Raw (q i)) ∧
    ∀ j, X j ∈ (Ideal.span (Set.range fun i => initial U (q i))).radical

theorem BoundaryTest.cuts {U : Mat m K} {q : ι → Relation m} (b : BoundaryTest U q) :
    Cuts U q := ⟨fun i => raw_valid (b.1 i),b.2⟩

theorem integral_open (m : ℕ) :
    ∃ F : Base m, F ≠ 0 ∧ ∃ q : Entry m → Relation m,
      ∀ (K : Type) [Field K] (φ : Base m →+* K), φ F ≠ 0 →
        BoundaryTest (φ.mapMatrix (universal m)) q ∧ UnitJac (φ.mapMatrix (universal m)) := by
  choose d h n a l using fun i : Entry m => integral_row i
  obtain ⟨s,v,b,w⟩ := integral_inverse m
  let q i := lifted i (d i) (a i)
  refine ⟨s * ∏ i, d i,mul_ne_zero v (Finset.prod_ne_zero_iff.mpr fun i _ => h i),q,?_⟩
  intro K _ φ nf
  rw [map_mul,map_prod,mul_ne_zero_iff,Finset.prod_ne_zero_iff] at nf
  refine ⟨⟨fun i => raw_lifted (l i),fun i => ?_⟩,specialized_inverse w φ nf.1⟩
  let I := Ideal.span (Set.range fun i => initial (φ.mapMatrix (universal m)) (q i))
  have z : C (φ (d i)) * X i ^ n i ∈ I :=
    (at_zero i (d i) (a i) φ) ▸ (show initial _ (q i) ∈ I from Ideal.subset_span ⟨i,rfl⟩)
  refine ⟨n i,?_⟩
  have y := I.mul_mem_left (C (φ (d i))⁻¹) z
  rwa [← mul_assoc,← map_mul,inv_mul_cancel₀ (nf.2 i (Finset.mem_univ _)),map_one,one_mul] at y

end SP03.PrimeFiber
