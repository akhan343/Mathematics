module
public import SP03.PlaneLinear

/-! Explicit small dot products and a right inverse test over a quadratic field. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Gauge.Plane
open Matrix
variable {m : ℕ} {R S : Type} [CommRing R] [CommRing S]


open Slice.Four

def accum : (n : ℕ) → (Fin n → R) → R
  | 0,_ => 0
  | n+1,f => f 0 + accum n (fun i => f i.succ)

theorem accum_sum (n : ℕ) (f : Fin n → R) : accum n f=∑ i, f i := by
  induction n with
  | zero => simp [accum]
  | succ n h => rw [accum,Fin.sum_univ_succ,h]

def small (A B : Frame m R) : Sq 2 R :=
  of fun i j => accum m (fun a => A (.inl a) i * B (.inl a) j) +
    accum m (fun a => A (.inr a) i * B (.inr a) j)
theorem small_eq (A B : Frame m R) : small A B=Aᵀ*B := by
  ext i j
  simp [small,accum_sum,Matrix.mul_apply,Fintype.sum_sum_type]

def turn (A : Frame m R) : Frame m R :=
  of (Sum.elim (fun a i => A (.inr a) i) (fun a i => - A (.inl a) i))
theorem turn_eq (A : Frame m R) : turn A=J m R*A := by
  ext i j
  cases i <;> simp [turn,(J_apply _ _ _).1,(J_apply _ _ _).2]

def smul2 {ι : Type} (A : Matrix ι (Fin 2) R) (B : Sq 2 R) : Matrix ι (Fin 2) R :=
  of fun i j => A i 0*B 0 j + A i 1*B 1 j
theorem smul2_eq {ι : Type} (A : Matrix ι (Fin 2) R) (B : Sq 2 R) : smul2 A B=A*B := by
  ext i j; simp [smul2,Matrix.mul_apply,Fin.sum_univ_two]

def scaleRow (d : Idx m → R) (A : Frame m R) : Frame m R := of fun i j => d i*A i j
theorem scale_eq (d : Idx m → R) (A : Frame m R) : scaleRow d A=diagonal d*A := by
  ext i j; rw [diagonal_mul]; rfl

def fb (A B : Frame m R) : Pair R :=
  ![small A B 0 0,small A B 1 1,small A B 0 1,small A (turn B) 0 1]
def fp (A : Frame m R) (p : Pair R) := smul2 A (symm p)+smul2 (turn A) (anti p)
def valueAt (d : Idx m → R) (x : State m R) : State m R :=
  let A := fstA x
  let B := sndB x
  let k := left x
  let l := right x
  put (fb B B - take3 k) (fb A A - take3 l)
    (fp A k + smul2 A (small A A)-scaleRow d B-A) (fp B l-scaleRow d A)

def image (d : Idx m → R) (x y : State m R) : State m R :=
  let A := fstA x
  let B := sndB x
  let C := fstA y
  let D := sndB y
  put (fb B D + fb D B - take3 (left y)) (fb A C + fb C A - take3 (right y))
    (fp A (left y)+fp C (left x)+smul2 A (small A C)-scaleRow d D)
    (fp B (right y)+fp D (right x)-scaleRow d C)

theorem image_ok (d : Idx m → R) (x y : State m R) :
    image d x y=slope (fstA x) (diagonal d) x y := by
  simp only [image,fb,fp,small_eq,turn_eq,smul2_eq,scale_eq,slope,bal,part,diagonal_transpose]
theorem value_ok (d : Idx m → R) (x : State m R) :
    valueAt d x=eq (fstA x) (diagonal d) x := by
  simp only [valueAt,fb,fp,small_eq,turn_eq,smul2_eq,scale_eq,eq,bal,part,diagonal_transpose]

instance : Fact (Nat.Prime 103) := ⟨by decide⟩
abbrev Fp := ZMod 103
instance : Fact (∀ r : Fp, r^2 ≠ (-1 : Fp)+0*r) := ⟨by decide +kernel⟩
abbrev Quad := QuadraticAlgebra Fp (-1) 0

def testFin : (n : ℕ) → (Fin n → Bool) → Bool
  | 0,_ => true
  | n+1,f => f 0 && testFin n (fun i => f i.succ)
theorem testFin_ok {n : ℕ} {f : Fin n → Bool} (h : testFin n f=true) (i : Fin n) : f i=true := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    rw [testFin,Bool.and_eq_true] at h
    cases i using Fin.cases with
    | zero => exact h.1
    | succ i => exact ih h.2 i

def idxTest (f : Idx m → Bool) := testFin m (fun i => f (.inl i)) && testFin m (fun i => f (.inr i))
theorem idx_ok {f : Idx m → Bool} (h : idxTest f=true) (i) : f i=true := by
  rw [idxTest,Bool.and_eq_true] at h
  cases i with
  | inl i => exact testFin_ok h.1 i
  | inr i => exact testFin_ok h.2 i

def all (f : Pos m → Bool) :=
  testFin 4 (fun i => f (.inl (.inl i))) && testFin 4 (fun i => f (.inl (.inr i))) &&
    idxTest (fun i => testFin 2 (fun j => f (.inr (.inl (i,j))))) &&
    idxTest (fun i => testFin 2 (fun j => f (.inr (.inr (i,j)))))
theorem each {f : Pos m → Bool} (h : all f=true) (i) : f i=true := by
  simp only [all,Bool.and_eq_true] at h
  rcases i with (i|i)|(⟨i,j⟩|⟨i,j⟩)
  · exact testFin_ok h.1.1.1 i
  · exact testFin_ok h.1.1.2 i
  · exact testFin_ok (idx_ok h.1.2 i) j
  · exact testFin_ok (idx_ok h.2 i) j

def num (i : Idx m) := Sum.elim (fun a : Fin m => a.val) (fun a : Fin m => m+a.val) i
def code : Pos m → ℕ
  | .inl (.inl i) => i.val
  | .inl (.inr i) => 4+i.val
  | .inr (.inl (i,j)) => 8+2*num i+j.val
  | .inr (.inr (i,j)) => 8+4*m+2*num i+j.val

def unpacked (n i : ℕ) : Quad :=
  ⟨(((n >>> (14*i)) % 128 : ℕ) : Fp),(((n >>> (14*i+7)) % 128 : ℕ) : Fp)⟩
def raw (m n : ℕ) : State m Quad := fun i => unpacked n (code i)
def pre (m n : ℕ) (i : Pos m) : State m Quad :=
  fun j => unpacked n (code i*(8+8*m)+code j)
def check (d : Idx m → Quad) (x : State m Quad) (b : ℕ) : Bool :=
  all (fun i => decide (valueAt d x i=0)) &&
    all (fun i => all (fun j => decide (image d x (pre m b i) j=(Pi.single i (1:Quad) : State m Quad) j)))

theorem checked {d : Idx m → Quad} {x : State m Quad} {b : ℕ} (a : check d x b=true) :
    Simple (fstA x) (diagonal d) x := by
  rw [check,Bool.and_eq_true] at a
  refine ⟨?_,?_⟩
  · rw [← value_ok]
    exact funext fun i => of_decide_eq_true (each a.1 i)
  rw [jac_det,← isUnit_iff_ne_zero,← LinearMap.isUnit_iff_isUnit_det,
    LinearMap.isUnit_iff_ker_eq_bot,LinearMap.ker_eq_bot]
  let : Finite Quad := Finite.of_injective (fun x : Quad => (x.re,x.im))
    (fun _ _ h => QuadraticAlgebra.ext (Prod.mk.inj h).1 (Prod.mk.inj h).2)
  apply Finite.injective_iff_surjective.mpr
  intro y
  let v := Pi.basisFun Quad (Pos m)
  have w (i : Pos m) : derivative (fstA x) (diagonal d) x (pre m b i)=v i := by
    rw [show v i=Pi.single i 1 from Pi.basisFun_apply _ _ _,derivative,LinearMap.coe_mk,
      AddHom.coe_mk,← image_ok]
    exact funext fun j => of_decide_eq_true (each (each a.2 i) j)
  refine ⟨∑ i, (v.repr y i) • pre m b i,?_⟩
  rw [map_sum]; simp only [map_smul,w]; exact v.sum_repr y

end SP03.Series.Gauge.Plane
end

