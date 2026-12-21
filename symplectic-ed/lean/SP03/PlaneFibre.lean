module
public import SP03.PlaneMarkedPole

/-! Finiteness of the whole independent diagonal fiber. No regularity hypothesis is needed. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Gauge.Plane
open Matrix


namespace Pole
variable {m : ℕ} {f : Series.F ≃+* ℂ} {U Z V : Mat m Series.F} {p q : ℚ}

variable {X Y D R : ComplexMat m} {A B E H : Frame m ℂ} {d : Idx m → ℂ}

variable {r : ℕ}
abbrev Seq := ℕ → ℂ
def stack (Z : ℕ → ComplexMat m) : Mat m Seq := of fun i j n => Z n i j

theorem stack_eq {S T : Mat m Seq}
    (h : ∀ n, (Pi.evalRingHom (fun _ : ℕ => ℂ) n).mapMatrix S =
      (Pi.evalRingHom (fun _ : ℕ => ℂ) n).mapMatrix T) : S=T := by
  ext i j n
  exact congrArg (fun Z : ComplexMat m => Z i j) (h n)

def jSeq (m : ℕ) : Mat m Seq := Matrix.fromBlocks 0 1 (-1) 0
def resSeq (P Q : Mat m Seq) := (P-Q)ᵀ*Q*jSeq m
theorem mapTrace (ψ : Seq →+* ℂ) (P : Mat m Seq) :
    ψ P.trace=(ψ.mapMatrix P).trace := AddMonoidHom.map_trace ψ P

theorem special (ψ : Seq →+* ℂ) :
    ψ.mapMatrix (jSeq m)=std m ℂ := by
  ext i j
  rcases i with i|i <;> rcases j with j|j <;>
    simp [jSeq,std_blocks,Matrix.one_apply,apply_ite ψ]

theorem preserve_side (ψ : Seq →+* ℂ) (P Q : Mat m Seq) :
    SP03.Series.side (ψ.mapMatrix P) (ψ.mapMatrix Q) ↔
    ψ.mapMatrix (Qᵀ*jSeq m*Q)=0 ∧
    ψ.mapMatrix ((resSeq P Q)ᵀ)=ψ.mapMatrix (-(resSeq P Q)) := by
  have tr (X : Mat m Seq) : ψ.mapMatrix Xᵀ=(ψ.mapMatrix X)ᵀ := rfl
  simp only [central_side_eq,skew,residual,resSeq,map_neg,map_mul,tr,map_sub,special]

theorem stack_side (ψ : Seq →+* ℂ) (P Q : Mat m Seq)
    (h : ∀ n, SP03.Series.side ((Pi.evalRingHom (fun _ : ℕ => ℂ) n).mapMatrix P)
      ((Pi.evalRingHom (fun _ : ℕ => ℂ) n).mapMatrix Q)) :
    SP03.Series.side (ψ.mapMatrix P) (ψ.mapMatrix Q) := by
  simp only [preserve_side] at h ⊢
  have v : Qᵀ*jSeq m*Q=0 := stack_eq fun n => by rw [map_zero]; exact (h n).1
  have w : (resSeq P Q)ᵀ= -(resSeq P Q) := stack_eq fun n => (h n).2
  rw [v,map_zero,w]
  exact ⟨rfl,rfl⟩

theorem preserve_rank (ψ : Seq →+* ℂ) (X : ℕ → ComplexMat m)
    (h : ∀ n,(X n).rank=r) : (ψ.mapMatrix (stack X)).rank=r := by
  choose G a b using fun n => (exact_rank _ _).mp (h n)
  have v : stack X*stack G*stack X=stack X := by
    apply stack_eq
    intro n
    rw [map_mul,map_mul]
    exact a n
  have w : (stack G*stack X).trace=(r:Seq) := by
    funext n
    change Pi.evalRingHom (fun _ : ℕ => ℂ) n (stack G*stack X).trace=(r:ℂ)
    rw [mapTrace,map_mul]
    exact b n
  rw [exact_rank]
  refine ⟨ψ.mapMatrix (stack G),?_,?_⟩
  · rw [← map_mul,← map_mul,v]
  · rw [← map_mul,← mapTrace,w,map_natCast]

theorem stack_eval (X : ℕ → ComplexMat m) (n : ℕ) :
    (Pi.evalRingHom (fun _ : ℕ => ℂ) n).mapMatrix (stack X) = X n := rfl

theorem stack_tr (ψ : Seq →+* ℂ) (P : Mat m Seq) :
    ψ.mapMatrix Pᵀ=(ψ.mapMatrix P)ᵀ := rfl

theorem stack_central (ψ : Seq →+* ℂ) (P Q : ℕ → ComplexMat m)
    (h : ∀ n, central (P n) (Q n)) :
    central (ψ.mapMatrix (stack P)) (ψ.mapMatrix (stack Q)) := by
  constructor
  · apply stack_side
    intro n
    rw [stack_eval,stack_eval]
    exact (h n).1
  · rw [← stack_tr,← stack_tr]
    apply stack_side
    intro n
    rw [stack_tr,stack_tr,stack_eval,stack_eval]
    exact (h n).2

theorem constant_diagonal (ψ : Seq →+* ℂ) (d : Idx m → ℂ) :
    ψ.mapMatrix (stack (fun _ => diagonal d)) =
      diagonal ((ψ.comp (Pi.constRingHom ℕ ℂ)) ∘ d) := by
  ext k l
  let φ := ψ.comp (Pi.constRingHom ℕ ℂ)
  change φ (diagonal d k l)=diagonal (φ ∘ d) k l
  simp [diagonal_apply,apply_ite φ]

theorem no_sequence (a : AlgebraicIndependent ℚ d) (h : r≤2) {i j : Idx m}
    (X : ℕ → ComplexMat m) (u : ∀ n, central (diagonal d) (X n))
    (v : ∀ n, (X n).rank=r) (k : Function.Injective (stack X i j)) : False := by
  obtain ⟨ψ,p⟩ := sequence_model
  have c := stack_central ψ (fun _ => diagonal d) X u
  rw [constant_diagonal] at c
  apply marked_impossible (i:=i) (j:=j) _ c ((preserve_rank ψ X v).le.trans h)
  exact sequence_independent a ψ p k

theorem entries_finite (a : AlgebraicIndependent ℚ d) (h : r≤2) (i j : Idx m) :
    Set.Finite (Set.range fun z : Centre (diagonal d) r => z.val i j) := by
  by_contra e
  let := Set.infinite_coe_iff.mpr e
  let y := Infinite.natEmbedding (Set.range fun z : Centre (diagonal d) r => z.val i j)
  choose W g using fun n => (y n).property
  apply no_sequence a h (i:=i) (j:=j) (fun n => (W n).val)
    (fun n => (W n).property.1) (fun n => (W n).property.2)
  intro x z f
  apply y.injective
  apply Subtype.ext
  rw [← g,← g]
  exact f

end Pole

end SP03.Series.Gauge.Plane
end

