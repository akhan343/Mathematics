module
public import SP03.FlowConclusion
public import SP03.OnePoint
public import SP03.GaugeCertificate
public import SP03.SteinCertificate
public import SP03.PacketBound
public import SP03.FlowResidualCoeff

/-! Exactness of unnormalized generic algebra points in the interval left by the orbit count. -/
@[expose] public section
noncomputable section
namespace SP03.FlowModuli
open Series Series.Gauge.Plane
set_option maxHeartbeats 2500000

theorem gap {m n : ℕ} (h : m ∣ n) (p : 0 < n) : n=m ∨ 2*m ≤ n := by
  obtain ⟨r,rfl⟩ := h
  by_cases k : r=1
  · left; simp [k]
  right
  have j : 0 < r := Nat.pos_of_mul_pos_left p
  rw [mul_comm 2]
  exact Nat.mul_le_mul_left _ (by omega)

theorem exact_degree {n : ℕ} (d : edDegree 4 ∣ n) (p : 0<n) (b : n<61956) :
    GenericCount 4 n := by
  have l := DiagPhase.PolynomialArc.rank_four
  have h := gap d p
  rw [generic_iff_degree]
  omega

theorem one_point {n : ℕ} (p : 0<n) (b : n<61956) :
    GenericCount 4 n ↔ ∃ q : Polynomial (DataField 4), q.natDegree=n ∧ ModularPoint q := by
  constructor
  · intro h
    obtain ⟨q,v,x,z,_⟩ := (single_certificate _ _ p).mp h
    exact ⟨q,v,x,z⟩
  rintro ⟨q,rfl,t⟩
  exact exact_degree (degree_dvd_modulus t) p b

theorem stein {n : ℕ} (p : 0<n) (b : n<61956) :
    GenericCount 4 n ↔ ∃ q : Polynomial (Stein.Base 4), q.natDegree=n ∧ Stein.Test q := by
  constructor
  · intro h
    obtain ⟨q,_,v,x,_,z,_⟩ := (Stein.criterion _ _).mp h
    exact ⟨q,v,x,z⟩
  rintro ⟨q,rfl,t⟩
  exact exact_degree t.dvd p b

/-- A proper multiple in rank four costs at least 560 and one in
rank three costs at least 1024 in the weighted sum. -/
theorem pair_exact {p q : Polynomial (DataField 4)} (u : 0<p.natDegree)
    (v : 0<q.natDegree) (a : Gauge.Test (show 3 ≤ 4 by decide) p)
    (b : Gauge.Test (show 4 ≤ 4 by decide) q)
    (h : 2160+2*p.natDegree+q.natDegree < 31538) :
    centreCount 4 3=p.natDegree ∧ centreCount 4 4=q.natDegree ∧
      GenericCount 4 (2160+2*p.natDegree+q.natDegree) := by
  have x := gap a.dvd u
  have y := gap b.dvd v
  have z := (remaining_four _).mp (degree_spec 4)
  have l := DiagPhase.PolynomialArc.rank_four
  have t := Triple.Packets.central_four
  rw [generic_iff_degree]
  omega

theorem pair {n : ℕ} (h : n < 31538) :
    GenericCount 4 n ↔ ∃ p q : Polynomial (DataField 4),
      0<p.natDegree ∧ 0<q.natDegree ∧
      Gauge.Test (show 3 ≤ 4 by decide) p ∧ Gauge.Test (show 4 ≤ 4 by decide) q ∧
      n=2160+2*p.natDegree+q.natDegree := by
  constructor
  · intro k
    obtain ⟨p,u,r,x,a,_⟩ := (Gauge.criterion (show 3 ≤ 4 by decide) _).mp rfl
    obtain ⟨q,v,s,y,b,_⟩ := (Gauge.criterion (show 4 ≤ 4 by decide) _).mp rfl
    exact ⟨p,q,u,v,⟨x,a⟩,⟨y,b⟩,by rw [r,s]; exact (remaining_four _).mp k⟩
  rintro ⟨p,q,u,v,a,b,rfl⟩
  exact (pair_exact u v a b h).2.2

theorem target :
    GenericCount 4 31392 ↔ ∃ p q : Polynomial (DataField 4),
      0<p.natDegree ∧ 0<q.natDegree ∧
      Gauge.Test (show 3 ≤ 4 by decide) p ∧ Gauge.Test (show 4 ≤ 4 by decide) q ∧
      2*p.natDegree+q.natDegree=29232 := by
  rw [pair (by decide : 31392 < 31538)]
  simp only [show ∀ x y : ℕ, 31392=2160+2*x+y ↔ 2*x+y=29232 by intros; omega]

theorem target_stein : GenericCount 4 31392 ↔
    ∃ q : Polynomial (Stein.Base 4), q.natDegree=31392 ∧ Stein.Test q :=
  stein (by decide) (by decide)

theorem equation14 {U : ComplexMat 4} (h : AlgebraicIndependent ℚ (flat U))
    (v : Flags.Choices U) :
    Merge.Integral v ↔ ∃ q : Polynomial (Stein.Base 4), q.natDegree=31392 ∧ Stein.Test q :=
  (Merge.Pack.integral_iff_degree h v).trans target_stein

theorem proposed_split {p q : Polynomial (DataField 4)}
    (a : Gauge.Test (show 3 ≤ 4 by decide) p)
    (b : Gauge.Test (show 4 ≤ 4 by decide) q)
    (x : p.natDegree=6816) (y : q.natDegree=15600) :
    centreCount 4 3=6816 ∧ centreCount 4 4=15600 ∧ GenericCount 4 31392 := by
  have t := pair_exact (by omega) (by omega) a b (by omega)
  rw [x,y] at t
  exact t

#print axioms equation14
#print axioms target
#print axioms target_stein

end SP03.FlowModuli
end
