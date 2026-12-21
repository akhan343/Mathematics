module
public import SP03.SlicePacking

/-! Exact count with the frame multiplicity, and its all-rank consequence. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Gauge.Slice
open Matrix
variable {m r : ℕ} {R : Type} [CommRing R]
variable {U Z : ComplexMat m} {A B : Thin m r}

def Roots (r : ℕ) (U : ComplexMat m) := {x : Full m r → ℂ // Good U x}

theorem cover (h : r ≤ m) (a : AlgebraicIndependent ℚ (flat U)) :
    Nonempty ((Centre U r × Label r) ≃ Roots r U) := by
  choose A B d s using fun z : Centre U r => normal_exists h a z.property.1 z.property.2
  let F (z : Centre U r × Label r) : Roots r U :=
    ⟨_,((s z.1).change z.2).good z.1.property.1⟩
  have inj : Function.Injective F := by
    rintro ⟨z,g⟩ ⟨w,k⟩ e
    have p : z=w := by
      apply Subtype.ext
      exact (((s z).change g).matrix U).symm.trans ((congrArg (fun t => matrix t.val) e).trans
        (((s w).change k).matrix U))
    subst w
    have b : A z*signed g=A z*signed k := congrArg (fun t => fstM (vec t.val)) e
    have l := congrArg (fun M : Thin m r => (A z)ᵀ*M) b
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,(s z).norm,Matrix.one_mul,Matrix.one_mul] at l
    rw [signed_inj l]
  have sur : Function.Surjective F := by
    rintro ⟨x,g⟩
    let z : Centre U r := ⟨matrix x,g.central,g.normal.rank⟩
    obtain ⟨l,p,q,b⟩ := (s z).unique_up_to g.normal
    refine ⟨(z,l),Subtype.ext ?_⟩
    have t := g.repack
    rw [p,q,b] at t
    exact t
  exact ⟨Equiv.ofBijective F ⟨inj,sur⟩⟩

theorem label_card (r : ℕ) : Fintype.card (Label r)=2^r * r.factorial := by
  rw [Fintype.card_prod,Fintype.card_perm,Fintype.card_fun,Fintype.card_bool,
    Fintype.card_fin,mul_comm]

theorem count (h : r ≤ m) (a : AlgebraicIndependent ℚ (flat U)) :
    Nonempty (Roots r U ≃ Fin (2^r * r.factorial * centreCount m r)) := by
  obtain ⟨f⟩ := cover h a
  obtain ⟨e⟩ := centre_spec a r
  refine ⟨f.symm.trans ((Equiv.prodCongr e (Equiv.refl _)).trans
    (Fintype.equivFinOfCardEq ?_))⟩
  rw [Fintype.card_prod,Fintype.card_fin,label_card,mul_comm]

theorem growth (h : r ≤ m) :
    2^r * r.factorial * centreCount m r ≤ (8*m*r)^(r^2) := by
  obtain ⟨U,a,_⟩ := witnesses m
  obtain ⟨e⟩ := count h a
  exact frame_bound h a (fun i => (e.symm i).val) (fun _ _ w => e.symm.injective
    (Subtype.ext w)) (fun i => (e.symm i).property)

theorem rank_two (h : 2 ≤ m) : centreCount m 2 ≤ 8192*m^4 := by
  have t := growth h
  norm_num [Nat.factorial] at t
  rw [show (8*m*2)^4 = 8*(8192*m^4) by ring] at t
  omega

theorem degree (a : AlgebraicIndependent ℚ (flat U)) :
    edDegree m = ∑ r : Fin (m+1), 2^(m-r.val) *
      (Nat.card (Roots r.val U) / (2^r.val * r.val.factorial)) := by
  rw [degree_centre]
  apply Finset.sum_congr rfl
  intro r _
  obtain ⟨e⟩ := count (Nat.le_of_lt_succ r.isLt) a
  rw [Nat.card_congr e,Nat.card_fin,Nat.mul_div_cancel_left _ (by positivity)]

theorem roots_iff (x : Full m r → ℂ) :
    Good U x ↔ (IsUnit (diagonal (diagP (par x))).det ∧ Separate (diagP (par x))) ∧
      polys (rows r U) x = 0 := by
  refine ⟨fun g => ⟨⟨g.reg,g.sep⟩,g.zero⟩,?_⟩
  rintro ⟨⟨k,s⟩,e⟩
  rw [rows_apply] at e
  exact (sys_iff (a:=(2:ℂ)⁻¹) (by norm_num) std_transpose x k s).mp e

end SP03.Series.Gauge.Slice
end
