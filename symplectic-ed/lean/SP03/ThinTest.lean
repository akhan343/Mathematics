module
public import SP03.ThinDegree

/-! Exact and upper tests using only fourteen independent parameters in rank four. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Gauge.Plane.Pole.Thin
open Matrix Pencil
variable {m : ℕ} {d : Idx m → ℂ} {Y : ComplexMat m}
variable {i j k l : Fin m}


open Compress Window SP03.Certificate Module
variable (t : Compress.Chart (data m))

def score (d h : ℕ) := increment t.rows d h

theorem fixed_exact {d h : ℕ} (v : score t (d+1) h=score t d (h+1)) :
    edDegree m=score t d (h+1) :=
  (reduced t).symm.trans (sound (low_degree t d) v).2

theorem complete (n : ℕ) : GenericCount m n ↔
    ∃ d h, score t (d+1) h=n ∧ score t d (h+1)=n := by
  rw [generic_iff_degree]
  constructor
  · intro v
    let : Module.Finite (Ground m) (Alg t.rows) := finite t
    obtain ⟨a,u⟩ := terminates t.rows
    obtain ⟨b,p⟩ := (u a le_rfl).2
    have k := p b le_rfl
    have z := (fixed_exact t k).symm.trans v
    exact ⟨a,b,k.trans z,z⟩
  rintro ⟨d,h,a,b⟩
  exact (fixed_exact t (d:=d) (h:=h) (a.trans b.symm)).trans b

theorem recycled (n : ℕ) :
    GenericCount m n ↔ ∃ d s h, (∀ i, t.rows i ∈ words (Reduced m) (Ground m) (d+1)) ∧
      leftScore t.rows d s h=n ∧ rightScore t.rows d s h=n := by
  let : Module.Finite (Ground m) (Alg t.rows) := finite t
  rw [generic_iff_degree,← reduced t,← recycled_iff t.rows n]
  rfl

theorem disproof (c : Compress.Chart (data 4)) {d h : ℕ}
    (v : score c (d+1) h=score c d h) (b : score c d h < 65664) :
    ¬∀ m, 1≤m → GenericCount m (prediction m) := by
  have l := (reduced c).symm.le.trans (one_sided (p:=c.rows) (d:=d) (h:=h) v)
  intro e
  have k := generic_iff_degree.mp (e 4 (by decide))
  rw [SP03.different.1] at k
  exact (Nat.not_lt_of_ge (k ▸ l)) b

theorem exact_four (c : Compress.Chart (data 4)) :
    GenericCount 4 31392 ↔ ∃ d h, score c (d+1) h=31392 ∧ score c d (h+1)=31392 :=
  complete c _

end SP03.Series.Gauge.Plane.Pole.Thin
