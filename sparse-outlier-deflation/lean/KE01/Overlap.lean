import KE01.Wedges

/-! # Aggregate support tests for the sampled Gram construction -/
noncomputable section
open Matrix Finset
namespace KE01.TracePower.Wedges
open Stack
variable {m n : ℕ} {a v : Vec n} {h D : ℝ}

def load (A : Rect m n) (v : Vec n) (i : Fin m) := ∑ j ∈ row A i, v j

theorem load_le (A : Rect m n) (_hh : 0 ≤ h) (_hD : 0 < D)
    (hb : ∀ c, a c ≤ h*(v c + 1/D)) (i : Fin m) :
    load A a i ≤ h*(load A v i + rowWidth A i / D) := by
  have he := sum_le_sum (s:=row A i) fun c _ => hb c
  rw [← mul_sum, sum_add_distrib, sum_const, nsmul_eq_mul, mul_one_div] at he
  exact he

theorem sum_load (A : Rect m n) (hh : 0 ≤ h) (hD : 0 < D)
    (hb : ∀ c, a c ≤ h*(v c + 1/D)) :
    ∑ i, load A a i ≤ h*((∑ i, load A v i) + (nnz A:ℝ)/D) := by
  refine (sum_le_sum (s:=univ) (fun i _ => load_le A hh hD hb i)).trans_eq ?_
  rw [← mul_sum,sum_add_distrib,← sum_div,nnz,Nat.cast_sum]

theorem aggregate (A : Rect m n) (hh : 1 ≤ h) (hD : 1 ≤ D)
    (ha : ∀ i, 0 ≤ a i) (hv : ∀ i, v i ≤ 1)
    (hb : ∀ c, a c ≤ h*(v c + 1/D))
    (hw : ∀ i, (rowWidth A i : ℝ) ≤ D^2) :
    budget A 1 a a ≤ h^2 * (2*(∑ i, (load A v i)^2) + 4*nnz A) := by
  have hh' : 0 ≤ h := zero_le_one.trans hh
  have hd := lt_of_lt_of_le zero_lt_one hD
  rw [nnz,Nat.cast_sum,mul_sum,mul_sum,← sum_add_distrib,mul_sum]
  refine sum_le_sum fun i _ => ?_
  let w : ℝ := rowWidth A i
  have h0 : 0 ≤ w := Nat.cast_nonneg _
  have h1 : 0 ≤ load A a i := sum_nonneg fun c _ => ha c
  have ht : load A v i ≤ w := (sum_le_sum (s:=row A i) (fun c _ => hv c)).trans_eq (by
    rw [sum_const,nsmul_eq_mul,mul_one]; rfl)
  have hw' : (w/D)^2 ≤ w := by
    rw [div_pow,div_le_iff₀ (by positivity),sq w]
    exact mul_le_mul_of_nonneg_left (hw i) h0
  have hs : load A a i ≤ h*(load A v i + w/D) := load_le A hh' hd hb i
  have hq : load A a i ^ 2 ≤ h^2*(2*(load A v i)^2 + 2*w) := by
    refine (pow_le_pow_left₀ h1 hs 2).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left
      (by linarith only [hw',sq_nonneg (load A v i - w/D)]) (by positivity)
  have hp : load A a i ≤ h^2*(2*w) := hs.trans
    (mul_le_mul (by nlinarith only [hh]) (by linarith only [ht,div_le_self h0 hD])
      (nonneg_of_mul_nonneg_right (h1.trans hs) (zero_lt_one.trans_le hh)) (by positivity))
  simp only [one_pow,one_mul]
  change load A a i * load A a i + load A a i ≤ h^2*(2*(load A v i)^2 + 4*w)
  linarith only [hq,hp]


variable {Ω : Type} [Fintype Ω]
/-- This bound also works for dependent choices on the final edge. -/
theorem visits (A : Rect m n) (p : History Ω) (z : Ω → Bits n)
    (hh : 0 ≤ h) (hD : 0 < D) (hb : ∀ c, p.avg (fun x => bit (z x c)) ≤ h*(v c + 1/D)) :
    p.avg (fun x => ∑ i, ∑ j ∈ row A i, bit (z x j)) ≤
      h*((∑ i, load A v i) + (nnz A:ℝ)/D) := by
  refine le_trans ?_ (sum_load A hh hD hb)
  unfold History.avg load
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact le_of_eq (sum_congr rfl fun _ _ => Finset.sum_comm)

#print axioms aggregate
#print axioms visits
end KE01.TracePower.Wedges
