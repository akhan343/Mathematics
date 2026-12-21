module
public import SP03.DiagLossBands

/-! Cancellation of all negative syzygies in one valuation interval. -/
@[expose] public section
noncomputable section
namespace SP03.Series.DiagonalLoss
open Matrix Gauge.Plane.Pole PrimeLift PrimeFiber
variable {m n : ℕ} {D V : ComplexMat m} {U Z : Mat m F}

open HahnSeries
abbrev P (m : ℕ) := PrimeFiber.Pol m ℂ
abbrev H (m : ℕ) := HahnSeries ℚ (P m)

variable {a p : ℚ} {g x : Entry m → H m} {w : H m}

theorem alternating (f : Finite {Y // critical D Y})
    (e : ∀ i, (g i).coeff 0 = PrimeFiber.equations D i)
    (h : ∀ i, Lower p (g i-C ((g i).coeff 0)))
    (v : ∀ i, Lower a (x i)) (b : a+p ≤ 0)
    (k : ∑ i, x i * g i=w) (z : Lower 0 w) :
    ∃ B : Entry m → Entry m → H m,
      (∀ i j, B i j= -B j i) ∧
      (∀ i j, Lower a (B i j)) ∧
      ∀ q, q<a+p → ∀ i, (x i).coeff q =
        ∑ j, (g j).coeff 0 * (B i j).coeff q := by
  classical
  have r (q : ℚ) : ∃ A : Entry m → Entry m → P m,
      (∀ i j, A i j = -A j i) ∧
      ((∀ i, (x i).coeff q=0) → ∀ i j, A i j = 0) ∧
      (q<a+p → ∀ i, (x i).coeff q=∑ j,(g j).coeff 0*A i j) := by
    by_cases u : ∀ i, (x i).coeff q=0
    · exact ⟨0,by simp,by simp,by simp [u]⟩
    by_cases s : q<a+p
    · have y := z _ (s.trans_le b)
      rw [← k,coeff_sum] at y
      have t : ∑ i, PrimeFiber.equations D i*(x i).coeff q=0 := by
        refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) y
        rw [(v i).head (h i) s,e,mul_comm]
      obtain ⟨A,l,d⟩ := Koszul.finite_syzygy f (fun i => (x i).coeff q) t
      exact ⟨A,l,fun z => (u z).elim,fun _ i => by simp only [e]; exact d i⟩
    exact ⟨0,by simp,by simp,fun v => (s v).elim⟩
  choose A u j l using r
  let B (s t : Entry m) : H m := ⟨fun q => A q s t,
    family_pwo x _ (fun q hq => j q hq s t)⟩
  refine ⟨B,?_,fun i k q hq => j q (fun i => v i q hq) i k,l⟩
  intro s t
  ext q : 2
  rw [coeff_neg]
  exact u q s t

theorem raise_order (f : Finite {Y // critical D Y})
    (e : ∀ i, (g i).coeff 0 = PrimeFiber.equations D i)
    (h : ∀ i, Lower p (g i-C ((g i).coeff 0)))
    (v : ∀ i, Lower a (x i)) (b : a+p ≤ 0)
    (k : ∑ i, x i * g i=w) (z : Lower 0 w) :
    ∃ y : Entry m → H m, (∀ i, Lower (a+p) (y i)) ∧ ∑ i, y i * g i=w := by
  obtain ⟨B,u,t,c⟩ := alternating f e h v b k z
  let y := fun i => x i-∑ j,g j*B i j
  refine ⟨y,?_,?_⟩
  · intro i q l
    change (x i-∑ j,g j*B i j).coeff q=0
    rw [coeff_sub,sub_eq_zero,c q l,coeff_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_comm (g j), (t i j).head (h j) l,mul_comm]
  let : CharZero (H m) := ⟨fun x y hxy => Nat.cast_injective (R:=P m)
    (C_injective (Γ:=ℚ) (by rw [map_natCast,map_natCast]; exact hxy))⟩
  simp only [y,sub_mul,Finset.sum_sub_distrib,k,skew_cancel g B u,sub_zero]

end SP03.Series.DiagonalLoss
end
