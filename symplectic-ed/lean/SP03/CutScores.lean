module
public import SP03.CutVerified

/-! Rank tests for the certified ten-parameter quotient. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Gauge.Plane.Pole.Cut
open Matrix Pencil
variable {m : ℕ} {d : Idx m → ℂ} {Y : ComplexMat m}
open PrimeFiber PrimeLift Compress
variable {R T : Type} [CommRing R] [CommRing T] {S : Set (Entry m)}

open Thin.Coordinate Module

open Window SP03.Certificate
variable (t : Compress.Chart (data support))

def score (d h : ℕ) := increment t.rows d h

theorem stable {d h : ℕ} (a : score t (d+1) h=score t d (h+1)) :
    edDegree 4=score t d (h+1) :=
  (t.dimension.trans rank_four_dimension).symm.trans
    (sound (fun i => t.preserve _ (Thin.two_steps _ d i)) a).2

theorem complete (n : ℕ) : GenericCount 4 n ↔
    ∃ d h, score t (d+1) h=n ∧ score t d (h+1)=n := by
  rw [generic_iff_degree]
  constructor
  · intro v
    let : Module.Finite (Ground support) (Alg t.rows) := (rank_four.2.2.2.2 t).1
    obtain ⟨a,u⟩ := terminates t.rows
    obtain ⟨b,p⟩ := (u a le_rfl).2
    have k := p b le_rfl
    have z := (stable t k).symm.trans v
    exact ⟨a,b,k.trans z,z⟩
  rintro ⟨d,h,a,b⟩
  exact (stable t (d:=d) (h:=h) (a.trans b.symm)).trans b

theorem exact_or_disprove :
    (GenericCount 4 31392 ↔ ∃ d h, score t (d+1) h=31392 ∧ score t d (h+1)=31392) ∧
    ((∃ d h, score t (d+1) h=score t d h ∧ score t d h < 65664) →
      ¬∀ m, 1≤m → GenericCount m (prediction m)) := by
  refine ⟨complete t _,?_⟩
  rintro ⟨d,h,a,b⟩ g
  have r := (t.dimension.trans rank_four_dimension).symm.le.trans
    (one_sided (p:=t.rows) (d:=d) (h:=h) a)
  have k := generic_iff_degree.mp (g 4 (by decide))
  rw [SP03.different.1] at k
  exact (Nat.not_lt_of_ge (k ▸ r)) b

end SP03.Series.Gauge.Plane.Pole.Cut
