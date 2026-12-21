module
public import SP03.FourCentres
public import SP03.TripleIndependent
public import Mathlib.Algebra.QuadraticAlgebra.Basic

/-! A gauge with no spectral denominators for the two-plane stratum. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Gauge.Plane
open Matrix
variable {m : ℕ} {R S : Type} [CommRing R] [CommRing S]


open Slice.Four
abbrev Pos (m : ℕ) := (Fin 4 ⊕ Fin 4) ⊕ Row m 2
abbrev State (m : ℕ) (R : Type) := Pos m → R
abbrev Frame (m : ℕ) (R : Type) := Tall m 2 R
abbrev Pair (R : Type) := Fin 4 → R
variable {E : Frame m R} {U : Mat m R}

def left (x : State m R) (i : Fin 4) := x (.inl (.inl i))
def right (x : State m R) (i : Fin 4) := x (.inl (.inr i))
def fstA (x : State m R) : Frame m R := fstM (x ∘ Sum.inr)
def sndB (x : State m R) : Frame m R := sndM (x ∘ Sum.inr)
def symm (q : Pair R) : Sq 2 R := !![q 0,q 2;q 2,q 1]
def anti (q : Pair R) : Sq 2 R := !![0,q 3;-q 3,0]
def put (p q : Pair R) (A B : Frame m R) : State m R :=
  Sum.elim (Sum.elim p q) (join A B)
def Z (x : State m R) := fstA x*(sndB x)ᵀ

theorem put_zero {p q : Pair R} {A B : Frame m R} :
    put p q A B = 0 ↔ p=0 ∧ q=0 ∧ A=0 ∧ B=0 :=
  ⟨fun e => ⟨congrArg left e,congrArg right e,congrArg fstA e,congrArg sndB e⟩,
    by rintro ⟨rfl,rfl,rfl,rfl⟩; funext i; rcases i with (_|_)|(_|_) <;> rfl⟩

omit [CommRing R] in
theorem unpack (x : State m R) : put (left x) (right x) (fstA x) (sndB x)=x := by
  funext i; rcases i with (_|_)|(_|_) <;> rfl

def bal (A B : Frame m R) : Pair R :=
  ![(Aᵀ*B) 0 0,(Aᵀ*B) 1 1,(Aᵀ*B) 0 1,(Aᵀ*(J m R*B)) 0 1]
def take3 (p : Pair R) : Pair R := ![p 0,p 1,p 2,0]
def part (A : Frame m R) (p : Pair R) :=
  A*symm p+J m R*A*anti p

def eq (E : Frame m R) (U : Mat m R) (x : State m R) : State m R :=
  let A := fstA x
  let B := sndB x
  let k := left x
  let l := right x
  put (bal B B - take3 k) (bal A A - take3 l)
    (part A k + E*(Eᵀ*A)-U*B-E) (part B l-Uᵀ*A)

def slope (E : Frame m R) (U : Mat m R) (x y : State m R) : State m R :=
  let A := fstA x
  let B := sndB x
  let C := fstA y
  let D := sndB y
  put (bal B D + bal D B - take3 (left y)) (bal A C + bal C A - take3 (right y))
    (part A (left y)+part C (left x)+E*(Eᵀ*C)-U*D)
    (part B (right y)+part D (right x)-Uᵀ*C)

def sqPart (y : State m R) : State m R :=
  put (bal (sndB y) (sndB y)) (bal (fstA y) (fstA y))
    (part (fstA y) (left y)) (part (sndB y) (right y))

def jac (E : Frame m R) (U : Mat m R) (x : State m R) : Matrix (Pos m) (Pos m) R :=
  of fun i j => slope E U x (Pi.single j 1) i

def Simple (E : Frame m R) (U : Mat m R) (x : State m R) :=
  eq E U x=0 ∧ (jac E U x).det≠0

theorem symm_map (f : R →+* S) (p : Pair R) : (symm p).map f=symm (f ∘ p) := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl
theorem anti_map (f : R →+* S) (p : Pair R) : (anti p).map f=anti (f ∘ p) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [anti]

theorem bal_map (f : R →+* S) (A B : Frame m R) (i) :
    f (bal A B i)=bal (A.map f) (B.map f) i := by
  have k (C : Frame m R) : (Aᵀ*C).map f=(A.map f)ᵀ*C.map f := by
    rw [Matrix.map_mul,Matrix.transpose_map]
  have l : (J m R*B).map f=J m S*(B.map f) := by rw [Matrix.map_mul,Slice.Four.map_J]
  fin_cases i
  · exact congrArg (fun M => M 0 0) (k B)
  · exact congrArg (fun M => M 1 1) (k B)
  · exact congrArg (fun M => M 0 1) (k B)
  · have v := k (J m R*B)
    rw [l] at v
    exact congrArg (fun M => M 0 1) v
theorem take_map (f : R →+* S) (p : Pair R) (i) : f (take3 p i)=take3 (f ∘ p) i := by
  fin_cases i <;> first | rfl | exact map_zero f
theorem part_map (f : R →+* S) (A : Frame m R) (p : Pair R) :
    (part A p).map f=part (A.map f) (f ∘ p) := by
  simp only [part,Matrix.map_add f (map_add f),Matrix.map_mul,Slice.Four.map_J,anti_map,symm_map]

theorem put_map (f : R →+* S) (p q : Pair R) (A B : Frame m R) :
    f ∘ put p q A B=put (f ∘ p) (f ∘ q) (A.map f) (B.map f) := by
  funext i; rcases i with (_|_)|(_|_) <;> rfl

theorem eq_map (f : R →+* S) (E : Frame m R) (U : Mat m R) (x : State m R) :
    f ∘ eq E U x=eq (E.map f) (U.map f) (f ∘ x) := by
  have l (A B : Frame m R) (p : Pair R) :
      f ∘ (bal A B-take3 p) = bal (A.map f) (B.map f)-take3 (f ∘ p) :=
    funext fun i => by simp only [Function.comp_apply,Pi.sub_apply,map_sub,bal_map,take_map]
  simp only [eq,put_map,l,Matrix.map_sub f (map_sub f),Matrix.map_add f (map_add f),
    Matrix.map_mul,Matrix.transpose_map,part_map]
  rfl

theorem slope_map (f : R →+* S) (E : Frame m R) (U : Mat m R) (x y : State m R) :
    f ∘ slope E U x y=slope (E.map f) (U.map f) (f ∘ x) (f ∘ y) := by
  have l (A B : Frame m R) (p : Pair R) :
      f ∘ (bal A B + bal B A - take3 p) =
        bal (A.map f) (B.map f) + bal (B.map f) (A.map f) - take3 (f ∘ p) :=
    funext fun i => by simp only [Function.comp_apply,Pi.sub_apply,Pi.add_apply,map_sub,map_add,
      bal_map,take_map]
  simp only [slope,put_map,l,Matrix.map_sub f (map_sub f),Matrix.map_add f (map_add f),
    Matrix.map_mul,Matrix.transpose_map,part_map]
  rfl

theorem jac_map (f : R →+* S) (E : Frame m R) (U : Mat m R) (x : State m R) :
    f.mapMatrix (jac E U x)=jac (E.map f) (U.map f) (f ∘ x) := by
  ext i j
  have a : f ∘ (Pi.single j (1:R) : State m R) = Pi.single j 1 := by
    funext l; simp [Pi.single_apply,apply_ite f]
  have w := slope_map f E U x (Pi.single j 1)
  rw [a] at w
  exact congrFun w i

theorem Z_map (f : R →+* S) (x : State m R) :
    f.mapMatrix (Z x) = Z (f ∘ x) := by
  rw [Z,RingHom.mapMatrix_apply,Matrix.map_mul,Matrix.transpose_map]; rfl

theorem Simple.map {x : State m R} (h : Simple E U x) (f : R →+* S) (i : Function.Injective f) :
    Simple (E.map f) (U.map f) (f ∘ x) := by
  rw [Simple,← eq_map,h.1,← jac_map,← RingHom.map_det]
  exact ⟨funext fun _ => map_zero f,(map_ne_zero_iff f i).mpr h.2⟩

end SP03.Series.Gauge.Plane
end

