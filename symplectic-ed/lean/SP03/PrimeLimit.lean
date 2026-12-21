module
public import SP03.PrimeCorrection

/-! Compatible corrections determine a p-adic symplectic critical point with
the specified reduction. The Jacobian determinant stays nonzero. -/
@[expose] public section
noncomputable section
namespace SP03.PrimeLift
open Matrix
variable {m p : ℕ}

variable [Fact p.Prime]
def integral (p : ℕ) [Fact p.Prime] := (Int.castRingHom ℤ_[p]).mapMatrix (m:=Idx m)
theorem map_integral {R : Type} [CommRing R] (f : ℤ_[p] →+* R) (U : Mat m ℤ) :
    f.mapMatrix (integral p U)=(Int.castRingHom R).mapMatrix U := by
  ext i j
  change f (U i j : ℤ_[p])=(U i j:R)
  rw [map_intCast]

theorem nonzero_det {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    {U X : Mat m R} (h : (jac (f.mapMatrix U) (f.mapMatrix X)).det≠0) :
    (jac U X).det≠0 := by
  rw [← jac_map,← RingHom.map_det] at h
  exact fun e => h (by rw [e,map_zero])

theorem exists_lift {U : Mat m ℤ} {X : Mat m (ZMod p)} (s : Simple (reduce p U) X) :
    ∃ A : Mat m ℤ_[p], (residue p).mapMatrix A=X ∧ Simple (integral p U) A := by
  obtain ⟨Z,h,g⟩ := tower s
  let B (n : ℕ) := Z (n-1)
  have step (i j : Idx m) (n : ℕ) : (p:ℤ)^n ∣ B (n+1) i j - B n i j := by
    cases n with
    | zero => simp
    | succ n =>
      obtain ⟨H,w⟩ := g n
      change _ ∣ Z (n+1) i j - Z n i j
      rw [w,Matrix.add_apply,add_sub_cancel_left]
      exact ⟨H i j,rfl⟩
  let A : Mat m ℤ_[p] := of fun i j => PadicInt.ofIntSeq (fun n => B n i j)
    (PadicInt.isCauSeq_padicNorm_of_pow_dvd_sub _ p (step i j))
  have e (n : ℕ) : (PadicInt.toZModPow (p:=p) n).mapMatrix A=reduce (p^n) (B n) :=
    Matrix.ext fun i j => PadicInt.toZModPow_ofIntSeq_of_pow_dvd_sub (fun n => B n i j) p
      (step i j) n
  have r : (residue p).mapMatrix A=X := by
    rw [← (h 0).1]
    exact Matrix.ext fun i j => residue_seq (f:=fun n => B n i j) (step i j)
  refine ⟨A,r,?_,nonzero_det (residue p) ?_⟩
  · apply Matrix.ext
    intro i j
    apply PadicInt.ext_of_toZModPow.mp
    intro n
    have z : (PadicInt.toZModPow (p:=p) n).mapMatrix (eqs (integral p U) A)=0 := by
      rw [eqs_map,e,map_integral,reduce,← eqs_map]
      change reduce (p^n) (eqs U (B n))=0
      cases n with
      | zero =>
        rw [pow_zero]
        exact Subsingleton.elim _ _
      | succ n =>
        obtain ⟨Q,l⟩ := (h n).2
        change reduce _ (eqs U (Z n))=0
        rw [l,reduce_smul,← Nat.cast_pow,ZMod.natCast_self,zero_smul]
    rw [Matrix.zero_apply,map_zero]
    exact congrArg (fun H : Mat m (ZMod (p^n)) => H i j) z
  · rw [r,map_integral]
    exact s.2

end SP03.PrimeLift
