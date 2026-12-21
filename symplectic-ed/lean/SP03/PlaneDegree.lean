module
public import SP03.TrioUpper
public import SP03.CentreOpen
public import SP03.CentreCertificate

/-! Exact generic count of the entire rank-two stratum, in every ambient dimension. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Gauge.Plane
open Matrix



open Filter Topology
variable {m : ℕ} {d : Idx m → ℂ}

theorem diagonal_exact (a : AlgebraicIndependent ℚ d) : ExactAt (diagonal d) := by
  obtain ⟨U,g,_⟩ := witnesses 3
  have b := g.comp (fun i : Idx 3 => (i,i)) (fun _ _ h => congrArg Prod.fst h)
  have v := Pole.diagonal_degree a b
  rw [(Trio.exact_three b).1] at v
  let := Pole.finite_diagonal a (le_refl 2)
  let := Fintype.ofFinite (Centre (diagonal d) 2)
  exact ⟨Fintype.equivFinOfCardEq (Nat.card_eq_fintype_card.symm.trans v)⟩

/-- The quartic counts every rank-two center at generic complex data. -/
theorem exact_degree (m : ℕ) :
    centreCount m 2=12*m.choose 2+80*m.choose 3+128*m.choose 4 := by
  obtain ⟨U,g,_⟩ := witnesses m
  have a := g.comp (fun i : Idx m => (i,i)) (fun _ _ h => congrArg Prod.fst h)
  exact compact_upper a (diagonal_exact a) (Pole.compact_specialization a)

theorem quartic_exact (m : ℕ) :
    3*(centreCount m 2:ℤ) = 2*m*((m:ℤ)-1)*(8*(m:ℤ)^2-20*m+17) := by
  rw [exact_degree]
  exact polynomial m

theorem principal_open (m : ℕ) : OnOpen fun u : Coords m =>
    Nonempty (Centre (matrixOf u) 2 ≃ Fin (12*m.choose 2+80*m.choose 3+128*m.choose 4)) := by
  rw [← exact_degree]
  exact centre_generic m 2

theorem local_exact (a : AlgebraicIndependent ℚ d) (h : 2 ≤ m) :
    BoundedNear (diagonal d) ∧ ∀ᶠ u in 𝓝 (flat (diagonal d)), ExactAt (matrixOf u) :=
  necessary a h (exact_degree m)

theorem contribution (m : ℕ) : weight m 2 =
    2^(m-2)*(12*m.choose 2+80*m.choose 3+128*m.choose 4) := by
  rw [weight_centre,exact_degree]

theorem three_exact : centreCount 3 2=116 := exact_degree 3
theorem four_exact : centreCount 4 2=520 := exact_degree 4
theorem four_weight : weight 4 2=2080 := contribution 4

theorem remaining_three : edDegree 3=264+centreCount 3 3 := by
  norm_num [degree_centre,Fin.sum_univ_succ,(end_counts 3).1,(end_counts 3).2,three_exact]
  omega

theorem remaining_four (d : ℕ) : GenericCount 4 d ↔
    d=2160+2*centreCount 4 3+centreCount 4 4 := by
  rw [rank_four_centres,four_exact]

theorem alternatives :
    (GenericCount 4 31392 ↔ 2*centreCount 4 3+centreCount 4 4=29232) ∧
    (GenericCount 4 65664 ↔ 2*centreCount 4 3+centreCount 4 4=63504) := by
  rw [remaining_four,remaining_four]
  omega

theorem four_collision : collisionCount 4=6928+2*centreCount 4 3 := by
  rw [collision_four,four_exact]

theorem two_certificates (d : ℕ) : edDegree 4 ≤ d ↔
    ∃ q t : Polynomial (DataField 4), centralCertificate 4 3 q ∧ centralCertificate 4 4 t ∧
      2160+2*q.natDegree+t.natDegree ≤ d := by
  have e := (remaining_four _).mp (degree_spec 4)
  constructor
  · intro h
    obtain ⟨q,v,j⟩ := (central_minimum 4 3).1
    obtain ⟨t,w,k⟩ := (central_minimum 4 4).1
    exact ⟨q,t,v,w,by omega⟩
  · rintro ⟨q,t,v,w,l⟩
    have c := (centre_upper_iff 4 3 q.natDegree).mpr ⟨q,v,le_rfl⟩
    have k := (centre_upper_iff 4 4 t.natDegree).mpr ⟨t,w,le_rfl⟩
    omega

end SP03.Series.Gauge.Plane
end

