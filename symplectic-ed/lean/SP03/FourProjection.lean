module
public import SP03.FourLower

/-! Four occupied cells determine four polynomial invariants of the pencil. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Gauge.Slice.Four
open Matrix
variable {m : ℕ} {R : Type} [CommRing R]

def lin (a b : ℂ) : V ℂ := ![b^2,a^2,2*a*b,1]
def cond (a b : V ℂ) : Sq 4 ℂ := of fun i j => lin (a i) (b i) j
def invariant (p : V ℂ) : V ℂ :=
  ![p 0,p 1,p 2 * p 3,-((p 0*p 1-p 2^2)*(1-p 3^2))]

def dualMat : Sq 4 ℂ :=
  of ![![-25/336,2925/17248,25/924,-575/4704],![16/15,72/245,0,-200/147],
       ![-5/63,-135/1078,20/693,155/882],![-2527/720,-3249/1760,35/396,1805/288]]

set_option maxHeartbeats 600000 in
theorem certificate : (cond northD southD).det ≠ 0 := by
  have h : dualMat * cond northD southD=1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.mul_apply,Matrix.one_apply,cond,dualMat,lin,northD,southD,Fin.sum_univ_succ]
  have t := congrArg Matrix.det h
  rw [det_mul,det_one] at t
  exact right_ne_zero_of_mul (t.symm ▸ one_ne_zero : dualMat.det*(cond northD southD).det ≠ 0)

theorem Oriented.det {n : Fin 4 → Idx m} (o : Oriented n)
    {d : Idx m → ℂ} (a : AlgebraicIndependent ℚ d) :
    IsUnit (cond (d ∘ n) (d ∘ Sum.swap ∘ n)).det := by
  let M (u : Idx m → ℂ) := cond (u ∘ n) (u ∘ Sum.swap ∘ n)
  have c : Continuous (fun u => (M u).det) := by
    apply Continuous.matrix_det
    apply continuous_matrix
    intro i j
    fin_cases j <;> simp [M,cond,lin] <;> fun_prop
  have g : (M (datum n)).det ≠ 0 := by
    have b : datum n ∘ n=northD := funext fun j => (o.data j).1
    have t : datum n ∘ Sum.swap ∘ n=southD := funext fun j => (o.data j).2
    unfold M
    rw [b,t]
    exact certificate
  obtain ⟨u,h,k⟩ := independent_near (datum n) (c.continuousAt.eventually_ne g)
  obtain ⟨f,w⟩ := conjugate h a
  have b : M d=f.toRingHom.mapMatrix (M u) := by
    ext i j
    fin_cases j <;> simp [M,cond,lin,w,map_ofNat]
  change IsUnit (M d).det
  rw [b,← RingHom.map_det]
  exact (isUnit_iff_ne_zero.mpr k).map _

theorem lin_eq {a b : ℂ} {p : V ℂ} (h : F a b p=0) :
    lin a b ⬝ᵥ invariant p=a^2*b^2 := by
  simp [dotProduct,lin,invariant,Fin.sum_univ_succ]
  unfold F at h
  linear_combination -h

def Occupied (n : Fin 4 → Idx m) (x : X m) := ∀ j, readV x (n j) ≠ 0

theorem determines {n : Fin 4 → Idx m} (o : Oriented n)
    {d : Idx m → ℂ} (a : AlgebraicIndependent ℚ d)
    {x y : X m} (h : Valid d (point x) (readV x)) (e : Occupied n x)
    (k : Valid d (point y) (readV y)) (g : Occupied n y) :
    invariant (point x) = invariant (point y) := by
  have f {z : X m} (u : Valid d (point z) (readV z)) (l : Occupied n z) (j) :
      F (d (n j)) (d (n j).swap) (point z)=0 := by
    by_contra t
    exact l j ((u.1 _).zero (isUnit_iff_ne_zero.mpr t))
  apply mulVec_injective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det _).mpr (o.det a))
  funext i
  exact (lin_eq (f h e i)).trans (lin_eq (f k g i)).symm

end SP03.Series.Gauge.Slice.Four
end
