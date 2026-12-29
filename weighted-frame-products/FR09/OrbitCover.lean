module
public import FR09.OrbitData

/-!
# Certifying coverage under unit multipliers
All four tables of data factor through one label map. Its invariance certifies
the full deformed sequences simultaneously for every parameter value.
-/
@[expose] public section

namespace FR09.Orbit.Input

def labelOK (v : Input) (u : ℕ) : Bool :=
  Bits.check v.d (fun i => v.labels (u*i%v.d) == v.labels i)

def atShift (v : Input) (t : ℕ) : Bool :=
  let i := v.reIdx t
  let j := v.imIdx t
  let u := v.unit t
  let s := v.s i
  (decide (i < v.k) && decide (j < v.k)) &&
    ((v.im i == false) && (v.im j == true) && (v.s j == s)) &&
    (Nat.gcd u v.d == 1) &&
    ((u*s%v.d == t) || ((u*s+t)%v.d == 0)) &&
    v.labelOK u

def coverOK (v : Input) : Bool :=
  Bits.check v.d fun t => t == 0 || v.atShift t

variable (v : Input) [NeZero v.d]

lemma label_eq {u : ℕ} (h : v.labelOK u) (i : Group v.d) :
    v.labels ((u : Group v.d) * i).val = v.labels i.val := by
  have hi := Bits.checked h i.val i.val_lt
  have e : ((u : Group v.d) * i).val = u * i.val % v.d := by
    rw [← ZMod.val_natCast, Nat.cast_mul, ZMod.natCast_zmod_val]
  rw [e]
  exact beq_iff_eq.mp hi

lemma corr_unit {u : ℕ} (hu : Nat.gcd u v.d = 1) (hl : v.labelOK u)
    (x : Point v.k) (s : Group v.d) :
    corr (step v.a v.AA x) (step v.b v.BB x) ((u : Group v.d)*s) =
    corr (step v.a v.AA x) (step v.b v.BB x) s := by
  have hi : IsUnit (u : Group v.d) := (ZMod.isUnit_iff_coprime _ _).mpr hu
  have hb : Function.Bijective (fun i : Group v.d => (u : Group v.d)*i) := by
    simpa only [IsUnit.unit_spec] using hi.unit.mulLeft_bijective
  unfold corr
  symm
  apply Fintype.sum_bijective _ hb
  intro j
  simp only [← mul_add,step,a,b,AA,BB,v.label_eq hl]

lemma mapped (t : Group v.d) (s u : ℕ)
    (hm : u*s%v.d = t.val ∨ (u*s+t.val)%v.d = 0) :
    (u : Group v.d) * (s : Group v.d) = t ∨ (u : Group v.d) * (s : Group v.d) = -t := by
  rcases hm with he|he
  · left
    apply ZMod.val_injective
    rw [← Nat.cast_mul,ZMod.val_natCast,he]
  · right
    apply eq_neg_of_add_eq_zero_left
    rw [← ZMod.val_natCast,Nat.cast_add,Nat.cast_mul,ZMod.natCast_zmod_val,
      ZMod.val_eq_zero] at he
    exact he

/-- Each checked representative supplies a complex zero for the entire
orbit of shifts, at every point of the parameter space. -/
theorem covers (h : v.coverOK) : Covers v.a v.b v.AA v.BB v.shift v.imag := by
  intro x hx t ht
  have hc := Bits.checked h t.val t.val_lt
  have h0 : t.val ≠ 0 := mt (ZMod.val_eq_zero t).mp ht
  have hp : v.atShift t.val := by
    simpa only [Bool.or_eq_true,beq_iff_eq,h0,false_or] using hc
  unfold atShift at hp
  simp only [Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq] at hp
  obtain ⟨⟨⟨⟨⟨hi,hj⟩,⟨hre,him⟩,hshift⟩,hu⟩,hm⟩,hl⟩ := hp
  have hrep : corr (step v.a v.AA x) (step v.b v.BB x) (v.s (v.reIdx t.val)) = 0 := by
    apply Complex.ext
    · simpa [part,imag,shift,hre] using hx ⟨_,hi⟩
    · simpa [part,imag,shift,him,hshift] using hx ⟨_,hj⟩
  have he := (v.corr_unit hu hl x (v.s (v.reIdx t.val))).trans hrep
  rcases v.mapped t _ _ hm with hh|hh
  · rwa [hh] at he
  · rw [hh,Cert.corr_reflection] at he
    simpa using congrArg star he

#print axioms covers

end FR09.Orbit.Input

