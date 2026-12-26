module
public import SP03.SymPlaceBoundary
public import SP03.PrimeHomogenize

/-! A sufficient test for nonescape by coordinate eliminants over the ten-variable
integer base. The test uses no information about generic multiplicities. -/
@[expose] public section
noncomputable section
namespace SP03.SymmetricCut.Place
open Matrix MvPolynomial PrimeFiber PrimeLift Module Series.Gauge.Plane.Pole
open scoped nonZeroDivisors
set_option maxHeartbeats 1500000

abbrev BaseRing := MvPolynomial Label ℤ
abbrev Frac := FractionRing BaseRing
abbrev model := data (X : Label → BaseRing)
abbrev ιB := algebraMap BaseRing Frac
abbrev genericData := ιB.mapMatrix model

variable {K : Type} [Field K] {n : ℕ} {i : Entry 4}

def atParams {R : Type} [CommRing R] (x : Label → R) : BaseRing →+* R :=
  eval₂Hom (Int.castRingHom R) x

theorem at_model {R : Type} [CommRing R] (x : Label → R) :
    (atParams x).mapMatrix model = data x := by
  rw [model,map_data]
  exact congrArg data (funext fun _ => eval₂Hom_X' _ _ _)

theorem eval_param {R : Type} [CommRing R] (x : Label → R) (b : BaseRing) :
    eval₂Hom (Int.castRingHom R) (PrimeFiber.entries (data x)) (rename pos b) = atParams x b := by
  have w : ∀ l, slot (pos l).1 (pos l).2 = some l := by decide +kernel
  induction b using MvPolynomial.induction_on with
  | C c => rw [rename_C,eval₂Hom_C,atParams,eval₂Hom_C]
  | add _ _ a b => rw [map_add,map_add,a,b,map_add]
  | mul_X q i h =>
    rw [map_mul,map_mul,h,map_mul,rename_X,eval₂Hom_X',atParams,eval₂Hom_X']
    simp only [PrimeFiber.entries,data,of_apply,w]
    rfl

def row (i : Entry 4) (d : BaseRing) (b : Fin n → BaseRing) :=
  lifted i (rename pos d) ((rename pos) ∘ b)

theorem row_valid {d : BaseRing} {b : Fin n → BaseRing}
    (h : powerRow i d b ∈ ideal model) : FamilyValid (row i d b) := by
  intro x _ Y hy t _
  let f := eval₂Hom (Int.castRingHom ℂ) (PrimeFiber.entries (data x))
  have a : f.mapMatrix (universal 4) = data x := sub_generic (data x) _
  rw [← a,row,evaluate]
  have z := Ideal.mem_map_of_mem (MvPolynomial.map (atParams x)) h
  rw [map_ideal,at_model] at z
  have v := mem_zero ((complex_equations _ _).mp hy) z
  simp only [powerRow,map_add,map_pow,map_mul,map_sum,map_C,map_X,eval_C,eval_X] at v
  have g (j : Fin n) : f ((rename pos ∘ b) j) * PrimeFiber.entries (t • Y) i ^ j.val *
      t^(n-j.val) = t^n * (atParams x (b j) * PrimeFiber.entries Y i ^ j.val) := by
    change f (rename pos (b j)) * (t * PrimeFiber.entries Y i)^j.val * t^(n-j.val) = _
    rw [show f (rename pos (b j)) = _ from eval_param x _,mul_pow,
      show atParams x (b j) * (t ^ j.val * PrimeFiber.entries Y i ^ j.val) * t^(n-j.val) =
        t ^ j.val * t ^ (n-j.val) * (atParams x (b j) * PrimeFiber.entries Y i ^ j.val) by ring,
      ← pow_add,Nat.add_sub_of_le j.isLt.le]
  simp_rw [g]
  rw [← Finset.mul_sum,show PrimeFiber.entries (t • Y) i=t * PrimeFiber.entries Y i from rfl,
    show f (rename pos d) = _ from eval_param x _,mul_pow,mul_left_comm (atParams x d),
    ← mul_add,v,mul_zero]

theorem row_initial (x : Label → K) (d : BaseRing) (b : Fin n → BaseRing) :
    initial (data x) (row i d b) = C (atParams x d) * X i ^ n := by
  let f := eval₂Hom (Int.castRingHom K) (PrimeFiber.entries (data x))
  have a : f.mapMatrix (universal 4) = data x := sub_generic (data x) _
  rw [← a,row,at_zero,show f (rename pos d) = _ from eval_param x _]

def PowerTest (x : Label → K) : Prop :=
  ∀ i, ∃ d : BaseRing, atParams x d ≠ 0 ∧
    ∃ n, ∃ b : Fin n → BaseRing, powerRow i d b ∈ ideal model

theorem power_cuts {x : Label → K} (t : PowerTest x) :
    ∃ q : Entry 4 → Relation 4, FamilyCuts x q := by
  choose d h n b v using t
  let q (i) := row i (d i) (b i)
  refine ⟨q,fun i => row_valid (v i),fun i => ?_⟩
  let I := Ideal.span (Set.range fun i => initial (data x) (q i))
  have z : C (atParams x (d i)) * X i ^ n i ∈ I :=
    (row_initial (i:=i) x (d i) (b i)) ▸ (show initial _ (q i) ∈ I from Ideal.subset_span ⟨i,rfl⟩)
  refine ⟨n i,?_⟩
  have y := I.mul_mem_left (C (atParams x (d i))⁻¹) z
  rwa [← mul_assoc,← map_mul,inv_mul_cancel₀ (h i),map_one,one_mul] at y

theorem power_finish {p : ℕ} [Fact p.Prime] (odd : (8 : ZMod p) ≠ 0) {z : Label → ZMod p}
    (t : PowerTest z) (rank : RankAtMost (data z) 3652) : GenericCount 4 31392 := by
  obtain ⟨_,c⟩ := power_cuts t
  exact one_prime odd c rank

#print axioms power_finish

end SP03.SymmetricCut.Place
end
