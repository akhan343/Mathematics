module
public import SP03.PrimeLimit

/-! Uniqueness inside the residue class of a nonsingular root. -/
@[expose] public section
noncomputable section
namespace SP03.PrimeLift
open Matrix
variable {m p : ℕ}

variable [Fact p.Prime]
theorem cast_inj (h : p ∣ p^1) : Function.Injective (ZMod.castHom h (ZMod p)) := by
  generalize e : p^1 = n at *
  rw [pow_one] at e
  subst n
  exact ZMod.castHom_injective _

theorem kernel {a : ℤ_[p]} (z : residue p a = 0) : (p:ℤ_[p]) ∣ a := by
  rw [residue,RingHom.comp_apply] at z
  have h := cast_inj (p:=p) (by simp) (z.trans (map_zero _).symm)
  rw [← RingHom.mem_ker,PadicInt.ker_toZModPow,pow_one,Ideal.mem_span_singleton] at h
  exact h

theorem div_mat {H : Mat m ℤ_[p]} (z : (residue p).mapMatrix H=0) :
    ∃ B : Mat m ℤ_[p], H=(p:ℤ_[p]) • B := by
  have g (i j) : (p:ℤ_[p]) ∣ H i j :=
    kernel (congrArg (fun M : Mat m (ZMod p) => M i j) z)
  choose q h using g
  exact ⟨of q,Matrix.ext fun i j => h i j⟩

theorem res_scale (n : ℕ) (H : Mat m ℤ_[p]) :
    (residue p).mapMatrix ((p:ℤ_[p])^(n+1) • H) = 0 := by
  apply Matrix.ext
  intro i j
  change residue p ((p:ℤ_[p])^(n+1) * H i j) = 0
  rw [map_mul,map_pow,map_natCast,ZMod.natCast_self,zero_pow (by omega),zero_mul]

theorem unique_lift {U : Mat m ℤ} {X : Mat m (ZMod p)}
    (s : Simple (reduce p U) X) {A B : Mat m ℤ_[p]}
    (r : (residue p).mapMatrix A=X) (t : (residue p).mapMatrix B=X)
    (a : eqs (integral p U) A=0) (b : eqs (integral p U) B=0) : B=A := by
  have pos : 0<p := Nat.Prime.pos (Fact.out)
  have e (n : ℕ) : ∃ H : Mat m ℤ_[p], B-A=(p:ℤ_[p])^n • H := by
    induction n with
    | zero => exact ⟨B-A,by simp⟩
    | succ n ih =>
      cases n with
      | zero =>
        rw [pow_one]
        exact div_mat (by rw [map_sub,r,t,sub_self])
      | succ n =>
        obtain ⟨H,h⟩ := ih
        have u := expansion (integral p U) A H ((p:ℤ_[p])^(n+1))
        rw [← h,add_sub_cancel,b,a,zero_add,sq,← smul_smul,← smul_add] at u
        have w := (smul_eq_zero.mp u.symm).resolve_left (pow_ne_zero _ (by exact_mod_cast pos.ne'))
        have z := congrArg (residue p).mapMatrix w
        rw [map_add,res_scale,add_zero,slope_map,r,map_integral,map_zero] at z
        have v : (residue p).mapMatrix H=0 :=
          jac_inj s.2 (z.trans (map_zero _).symm)
        obtain ⟨T,f⟩ := div_mat v
        exact ⟨T,by rw [h,f,smul_smul,← pow_succ]⟩
  apply sub_eq_zero.mp
  apply Matrix.ext
  intro i j
  apply PadicInt.ext_of_toZModPow.mp
  intro n
  obtain ⟨H,h⟩ := e n
  rw [Matrix.zero_apply,map_zero,← RingHom.mem_ker,PadicInt.ker_toZModPow,Ideal.mem_span_singleton,h]
  exact ⟨H i j,rfl⟩

theorem hensel {U : Mat m ℤ} {X : Mat m (ZMod p)} (s : Simple (reduce p U) X) :
    ∃! A : Mat m ℤ_[p], (residue p).mapMatrix A=X ∧ eqs (integral p U) A=0 := by
  obtain ⟨A,r,h⟩ := exists_lift s
  exact ⟨A,⟨r,h.1⟩,fun _ e => unique_lift s r e.1 h.1 e.2⟩

end SP03.PrimeLift
