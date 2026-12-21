module
public import SP03.PlaneDegree
public import SP03.GaugeCertificate
public import SP03.TwoCentre
public import SP03.TripleFour

/-! The symbolic two-plane quotient, improved certificate thresholds and the two-plane contraction. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Gauge.Plane
open Matrix



theorem symbolic_two {m : ℕ} (h : 2 ≤ m) :
    Module.finrank (DataField m) (AlgebraOf h)=12*m.choose 2+80*m.choose 3+128*m.choose 4 ∧
    IsField (AlgebraOf h) ∧ Irreducible (eliminant h) ∧
    (eliminant h).natDegree=12*m.choose 2+80*m.choose 3+128*m.choose 4 :=
  ⟨(dimension_eq h).trans (exact_degree _),field h,(primitive h).1,
    (primitive h).2.trans (exact_degree _)⟩

theorem quotient_520 :
    Module.finrank (DataField 4) (AlgebraOf (show 2 ≤ 4 by decide))=520 :=
  (symbolic_two (by decide : 2 ≤ 4)).1

theorem symbolic_four (d : ℕ) : GenericCount 4 d ↔
    d=2160+2*dimension (show 3 ≤ 4 by decide)+dimension (show 4 ≤ 4 by decide) := by
  rw [dimension_eq,dimension_eq,remaining_four]

theorem residues_four (d : ℕ) :
    GenericCount 4 d ↔ ∃ q t : Polynomial (DataField 4),
    0 < q.natDegree ∧ 0 < t.natDegree ∧
    Certificate (show 3 ≤ 4 by decide) q ∧ Certificate (show 4 ≤ 4 by decide) t ∧
    d=2160+2*q.natDegree+t.natDegree := by
  rw [remaining_four]
  constructor
  · intro b
    obtain ⟨q,y,c,v⟩ := (criterion (show 3 ≤ 4 by decide) _).mp rfl
    obtain ⟨s,z,e,w⟩ := (criterion (show 4 ≤ 4 by decide) _).mp rfl
    exact ⟨q,s,y,z,v,w,by rwa [c,e]⟩
  · rintro ⟨q,t,y,z,v,w,h⟩
    rwa [v.exact y,w.exact z]

theorem lower_three : 216 ≤ centreCount 3 3 := by
  have := remaining_three
  have := Triple.rank_three
  omega

theorem lower_four : 432 ≤ centreCount 4 4 := by
  have k := centre_convolution 3 1 4
  norm_num [convolution,counts,Fin.sum_univ_succ,(end_counts 1).2] at k
  have := lower_three
  omega

theorem proper_divisor {x y : ℕ} (v : 0 < y) (d : x ∣ y) : x=y ∨ 2*x≤y := by
  obtain ⟨z,rfl⟩ := d
  by_cases e : z=1
  · left;rw [e,mul_one]
  have p : 0 < z := Nat.pos_of_mul_pos_left v
  right
  rw [mul_comm]
  exact Nat.mul_le_mul_left _ (by omega)

theorem weak_three {q : Polynomial (DataField 3)} (e : q.natDegree=280)
    (h : Test (show 3 ≤ 3 by decide) q) : GenericCount 3 544 := by
  have i := proper_divisor (by omega : 0 < q.natDegree) h.dvd
  have := lower_three
  rw [generic_iff_degree,remaining_three]
  omega

theorem weak_four {q t : Polynomial (DataField 4)} (j : q.natDegree=6816) (k : t.natDegree=15600)
    (h : Test (show 3 ≤ 4 by decide) q) (w : Test (show 4 ≤ 4 by decide) t) :
    ¬ (∀ m, 1 ≤ m → GenericCount m (prediction m)) ∧
    (24576 < edDegree 4 → GenericCount 4 31392 ∧ collisionCount 4=20560) := by
  have a := proper_divisor (by omega : 0 < q.natDegree) h.dvd
  have b := proper_divisor (by omega : 0 < t.natDegree) w.dvd
  have d := (remaining_four _).mp (degree_spec 4)
  constructor
  · intro g
    have v := (generic_iff_degree.mp (g 4 (by decide))).trans SP03.different.1
    omega
  · rw [remaining_four,four_collision]
    omega

theorem combined_discriminant :
    (GenericCount 4 31392 ∧ collisionCount 4=20560) ↔
    (centreCount 4 3=6816 ∧ centreCount 4 4=15600) := by
  rw [remaining_four,four_collision]
  omega

theorem two_contraction (m : ℕ) :
    (centreCount m 2 : ℤ) + Two.diagonal m =
      2*m*(4*((m:ℤ)-1)^2 - 2*((m:ℤ)-1)) := by
  apply mul_left_cancel₀ (by norm_num : (3:ℤ) ≠ 0)
  rw [mul_add,quartic_exact,Two.diagonal_formula]
  ring

theorem bundle_two {m : ℕ} {C : ℕ → ℤ} (hm : 2 ≤ m) (h : coneData m C) :
    bundle m 2 C=Two.diagonal m := by
  have b := bundle_to_centre_two hm (h 1 le_rfl (by omega)) (h 2 (by decide) hm)
  linear_combination b - two_contraction m

end SP03.Series.Gauge.Plane
end

