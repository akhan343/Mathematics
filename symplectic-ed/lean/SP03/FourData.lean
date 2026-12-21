module
public import SP03.FourNice

/-! Exact rational data for the two branches and their sign variants. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Gauge.Slice.Four
open Matrix
variable {m : ℕ} {R : Type} [CommRing R]

abbrev Branch := Bool × Bool
def northD : V ℂ := ![-2,-7/4,-19/8,7/4]
def southD : V ℂ := ![1,7/3,-19/5,-7/5]
def params (b : Branch) : V ℂ :=
  ![4,1,sign b.2*(if b.1 then 2 else 1),sign b.2*(if b.1 then 1/2 else 1)]
def amp (b : Bool) : V ℂ :=
  if b then ![1667/6720,750529/344960,1369/3696,-11253/6272]
  else ![1667/1680,4441/1760,361/924,-93/32]
def raw (b : Bool) : Fin 4 → V ℂ :=
  if b then ![![1,-2,-4,-4],![1,3/26,-28/13,-21/26],
    ![1,-65/148,-76/37,95/148],![1,-5/22,28/11,35/22]]
  else ![![1,2,-1,1],![1,3/4,-13/7,-3/28],![1,-5/8,-37/19,65/152],![1,5/4,11/7,-5/28]]
def direction (b : Branch) (j : Fin 4) : V ℂ :=
  ![1,sign b.2*raw b.1 j 1,raw b.1 j 2,sign b.2*raw b.1 j 3]

def coeff (b : Bool) : Fin 4 → V ℂ :=
  if b then ![![-25/1344, 54925/68992, 1369/3696, -2783/18816],
      ![4/15, 338/245, 0, -242/147],
      ![7369/120960, 5423041/2069760, -329929/332640, -2860561/1693440],
      ![2231/483840, -50531/752640, -17797/120960, 1420177/6773760]]
  else ![![-25/336, 325/352, 361/924, -23/96],
      ![16/15, 8/5, 0, -8/3],
      ![-15289/15120, -10489/5280, -16967/41580, 14713/4320],
      ![2527/2160, 17689/5280, -2527/5940, -17689/4320]]

def inverse (b : Branch) : Sq 4 ℂ :=
  of fun i j => (if i < 2 then 1 else sign b.2)*coeff b.1 i j

theorem data_cell (b : Branch) (j : Fin 4) :
    Cell (northD j) (southD j) (params b) (direction b j) ∧
    Active (northD j) (southD j) (params b) (direction b j) ∧
    F (southD j) (northD j) (params b) ≠ 0 ∧ amp b.1 j ≠ 0 := by
  rcases b with ⟨_|_,_|_⟩ <;> fin_cases j <;>
    norm_num [Cell,Active,F,northD,southD,params,sign,raw,direction,amp]

set_option maxHeartbeats 2000000 in
theorem invertible (b : Branch) : IsUnit (spanMat (direction b)).det := by
  have h : inverse b * spanMat (direction b)=1 := by
    ext i j
    rcases b with ⟨_|_,_|_⟩ <;> fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.mul_apply,Matrix.one_apply,inverse,coeff,spanMat,
        direction,sign,raw,row,Fin.sum_univ_succ]
  have l := congrArg Matrix.det h
  rw [det_mul,det_one] at l
  exact isUnit_of_mul_isUnit_right (by rw [l]; exact isUnit_one)

theorem balance (b : Branch) : ∑ j, amp b.1 j • row (direction b j)=goal ℂ := by
  funext i
  rcases b with ⟨_|_,_|_⟩ <;> fin_cases i <;>
    norm_num [Fin.sum_univ_succ,amp,direction,sign,raw,row,goal]

theorem params_inj : Function.Injective params := by
  rintro ⟨a,b⟩ ⟨c,d⟩ h
  have t := congrFun h 2
  cases a <;> cases b <;> cases c <;> cases d <;> first | rfl | norm_num [params,sign] at t

abbrev Tag := Branch × (Fin 4 → Bool)
def root (b : Bool) (j : Fin 4) := (IsAlgClosed.exists_pow_nat_eq (amp b j) (n:=2) (by decide)).choose
def factor (t : Tag) (j : Fin 4) := sign (t.2 j)*root t.1.1 j
def vector (t : Tag) (j : Fin 4) : V ℂ := factor t j • direction t.1 j

theorem factor_sq (t : Tag) (j : Fin 4) : factor t j ^ 2 = amp t.1.1 j := by
  rw [factor,mul_pow,show sign (t.2 j)^2=1 from (pow_two _).trans (sign_sq _),one_mul]
  exact (IsAlgClosed.exists_pow_nat_eq (amp t.1.1 j) (n:=2) (by decide)).choose_spec

theorem factor_ne (t : Tag) (j : Fin 4) : factor t j ≠ 0 := by
  intro h
  apply (data_cell t.1 j).2.2.2
  rw [← factor_sq t j,h]
  norm_num

theorem seed_span (t : Tag) : (spanMat (vector t)).det ≠ 0 := by
  have b : spanMat (vector t) = diagonal (amp t.1.1)*spanMat (direction t.1) := by
    ext i j
    simp [spanMat,vector,diagonal_mul,row_scale,factor_sq]
  rw [b,det_mul,det_diagonal]
  exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun j _ => (data_cell t.1 j).2.2.2)
    (isUnit_iff_ne_zero.mp (invertible _))

theorem tag_inj {t s : Tag} (p : params t.1=params s.1) (w : vector t=vector s) : t=s := by
  obtain ⟨b,u⟩ := t
  obtain ⟨c,y⟩ := s
  obtain rfl : b=c := params_inj p
  refine Prod.ext rfl (funext fun i => ?_)
  have h : factor (b,u) i=factor (b,y) i := by
    simpa [vector,direction] using congrFun (congrFun w i) 0
  have e := mul_right_cancel₀ (right_ne_zero_of_mul (factor_ne (b,u) i)) h
  change sign (u i)=sign (y i) at e
  change u i=y i
  cases l : u i <;> cases k : y i <;> first | rfl | norm_num [l,k,sign] at e

end SP03.Series.Gauge.Slice.Four
end
