module
public import SP03.PrimePlace

/-! Normalize a nonzero matrix by an entry of maximal norm. This applies
both to a pole at infinity and to the difference of two integral lifts. -/
@[expose] public section
noncomputable section
namespace SP03.PrimeFiber
open Matrix PrimeLift
variable {m p : ℕ} [Fact p.Prime]


theorem characteristic (p : ℕ) [h : Fact p.Prime] : CharP (k p) p :=
  (CharP.charP_iff_prime_eq_zero h.out).mpr (red_p p)

theorem normalize {A : Mat m ℂ_[p]} (ne : A ≠ 0) :
    ∃ i j, ∃ H : Mat m (O p), A i j ≠ 0 ∧ H i j = 1 ∧
      A = A i j • (inc p).mapMatrix H := by
  obtain ⟨r,s,w⟩ : ∃ r s, A r s ≠ 0 := by
    by_contra! h
    exact ne (Matrix.ext h)
  have nz : (Finset.univ : Finset (Entry m)).Nonempty := ⟨(r,s),Finset.mem_univ _⟩
  obtain ⟨⟨i,j⟩,_,h⟩ := Finset.exists_max_image _ (fun a : Entry m => ‖A a.1 a.2‖) nz
  have g (a b) : ‖A a b‖ ≤ ‖A i j‖ := h (a,b) (Finset.mem_univ _)
  have hi := (norm_pos_iff.mpr w).trans_le (g r s)
  have z := norm_pos_iff.mp hi
  let H : Mat m (O p) := of fun a b =>
    ⟨A a b / A i j,(mem_iff _).mpr (by rw [norm_div]; exact div_le_one_of_le₀ (g a b) hi.le)⟩
  refine ⟨i,j,H,z,Subtype.ext (div_self z),Matrix.ext (fun a b => ?_)⟩
  change A a b = A i j * (A a b / A i j)
  exact (mul_div_cancel₀ _ z).symm

theorem factor {A : Mat m (O p)} (n : A ≠ 0) :
    ∃ i j, ∃ H : Mat m (O p), A i j ≠ 0 ∧ H i j = 1 ∧ A = A i j • H := by
  have g : Function.Injective (inc p) := Subtype.val_injective
  have a : (inc p).mapMatrix A ≠ 0 :=
    fun z => n (Matrix.map_injective g (z.trans (map_zero (inc p).mapMatrix).symm))
  obtain ⟨i,j,H,s,t,w⟩ := normalize a
  refine ⟨i,j,H,fun e => s (by change inc p (A i j) = 0; rw [e,map_zero]),t,?_⟩
  apply Matrix.map_injective g
  change (inc p).mapMatrix A = (inc p).mapMatrix (A i j • H)
  rw [w]
  ext a b
  exact (map_mul (inc p) (A i j) (H a b)).symm

theorem scale_map {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (x : R) (A : Mat m R) : f.mapMatrix (x • A)=f x • f.mapMatrix A :=
  Matrix.ext fun i j => map_mul f x (A i j)

theorem unique {U A B : Mat m (O p)} (a : eqs U A = 0) (b : eqs U B = 0)
    (r : (red p).mapMatrix B = (red p).mapMatrix A)
    (s : (jac ((red p).mapMatrix U) ((red p).mapMatrix A)).det ≠ 0) : B = A := by
  by_contra ne
  obtain ⟨i,j,H,n,t,e⟩ := factor (sub_ne_zero.mpr ne)
  let x := (B-A) i j
  have z : red p x = 0 := by
    have u : (red p).mapMatrix (B-A)=0 := by rw [map_sub,r,sub_self]
    exact congrArg (fun M : Mat m (k p) => M i j) u
  have k₀ := expansion U A H x
  rw [show x • H = B-A from e.symm,add_sub_cancel,b,a,zero_add,sq,← smul_smul,← smul_add] at k₀
  have k₁ := congrArg (red p).mapMatrix ((smul_eq_zero.mp k₀.symm).resolve_left n)
  rw [map_add,scale_map,z,zero_smul,add_zero,slope_map,map_zero] at k₁
  have k₂ : (red p).mapMatrix H = 0 := jac_inj s (k₁.trans (map_zero _).symm)
  have u : red p (H i j) = 0 := congrArg (fun M : Mat m (k p) => M i j) k₂
  rw [t,map_one] at u
  exact one_ne_zero u

theorem solve {U A : Mat m (O p)}
    (s : (jac ((red p).mapMatrix U) ((red p).mapMatrix A)).det ≠ 0)
    (Q : Mat m (O p)) : ∃ H, slope U A H = Q := by
  rw [← jac_map,← RingHom.map_det,IsLocalRing.residue_ne_zero_iff_isUnit,jac_det,
    ← LinearMap.isUnit_iff_isUnit_det] at s
  obtain ⟨g,h⟩ := isUnit_iff_exists_inv.mp s
  exact ⟨g Q, (congrArg (fun f : Module.End (O p) (Mat m (O p)) => f Q) h)⟩

end SP03.PrimeFiber
