module
public import SP03.FlagCritical

/-! A finite signed critical index on pairs of isotropic extensions, measured in transverse eigenbases. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Flags
open Matrix Pencil
variable {m n : ℕ} {U Z : ComplexMat m}

variable {j : ℕ}

structure Frames (U : ComplexMat m) (j : ℕ) where
  l : ComplexMat m → Rect m (m-j) ℂ
  r : ComplexMat m → Rect m (m-j) ℂ
  d : ComplexMat m → Fin (m-j) → ℂ
  valid : ∀ Z, Z.rank=j → central U Z → Adapted U Z (l Z) (r Z) (d Z)

theorem frames (a : AlgebraicIndependent ℚ (flat U)) (j : ℕ) : Nonempty (Frames U j) := by
  classical
  have t (Z : ComplexMat m) :
      ∃ L R : Rect m (m-j) ℂ, ∃ d, Z.rank=j → central U Z → Adapted U Z L R d := by
    by_cases e : Z.rank=j ∧ central U Z
    · obtain ⟨rfl,c⟩ := e
      obtain ⟨L,R,d,v⟩ := exists_adapted a c
      exact ⟨L,R,d,fun _ _ => v⟩
    exact ⟨0,0,0,fun k c => False.elim (e ⟨k,c⟩)⟩
  choose l r d h using t
  exact ⟨l,r,d,h⟩

abbrev Label (n : ℕ) := Finset (Idx n) × Finset (Idx n)

def Packet (v : Frames U j) (k : ℕ) :=
  {p : ComplexMat m × Label (m-j) // p.1.rank=j ∧
    check U p.1 (v.l p.1) (v.r p.1) k p.2.1 p.2.2}

theorem packet_iff (a : AlgebraicIndependent ℚ (flat U)) (v : Frames U j)
    (h : 0<j) (k : ℕ) (Z : ComplexMat m) (s : Label (m-j)) :
    (Z.rank=j ∧ check U Z (v.l Z) (v.r Z) k s.1 s.2) ↔
      (central U Z ∧ Z.rank=j) ∧ s ∈ lists (m-j) k := by
  by_cases e : Z.rank=j
  · have n : Z≠0 := fun q => by rw [q,Matrix.rank_zero] at e; omega
    rw [check_iff a n (v.valid Z e)]
    simp [e]
  · simp [e]

def packetEquiv (a : AlgebraicIndependent ℚ (flat U)) (v : Frames U j)
    (h : 0<j) (k : ℕ) : Packet v k ≃ Centre U j × ↥(lists (m-j) k) where
  toFun p :=
    let w := (packet_iff a v h k _ _).mp p.property
    (⟨p.val.1,w.1⟩, ⟨p.val.2,w.2⟩)
  invFun p := ⟨(p.1.val,p.2.val),
    (packet_iff a v h k _ _).mpr ⟨p.1.property,p.2.property⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem packet_count (a : AlgebraicIndependent ℚ (flat U)) (v : Frames U j)
    (h : 0<j) (k : ℕ) :
    Finite (Packet v k) ∧
    Nat.card (Packet v k)=centreCount m j * (lists (m-j) k).card := by
  let := finite_centre a j
  let e := packetEquiv a v h k
  exact ⟨Finite.of_equiv _ e.symm,by
    rw [Nat.card_congr e,Nat.card_prod,centre_card a,Nat.card_eq_fintype_card,
      Fintype.card_coe]⟩

abbrev Choices (U : ComplexMat m) := ∀ j, Frames U j
theorem choices (a : AlgebraicIndependent ℚ (flat U)) : Nonempty (Choices U) :=
  ⟨fun j => Classical.choice (frames a j)⟩

def index (v : Choices U) (r : ℕ) : ℤ :=
  ∑ i ∈ Finset.range r, (-1:ℤ)^i * Nat.card (Packet (v (i+1)) (r-(i+1)))

theorem index_eq (a : AlgebraicIndependent ℚ (flat U)) (v : Choices U) (r : ℕ) :
    index v r = ∑ i ∈ Finset.range r, (-1:ℤ)^i *
      (centreCount m (i+1) * (lists (m-(i+1)) (r-(i+1))).card : ℕ) := by
  exact Finset.sum_congr rfl fun i _ =>
    congrArg (fun x : ℕ => (-1:ℤ)^i * x) (packet_count a (v (i+1)) (Nat.succ_pos i) (r-(i+1))).2

end SP03.Series.Flags
end
