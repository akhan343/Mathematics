module
public import SP03.PlaneWitness

/-! Lift a list of regular points, place it on a prescribed support and retain the open conditions. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Gauge.Plane
open Matrix


open PrimeFiber
variable {m n : ℕ} {ι : Type}
abbrev D := O 103
abbrev K := k 103

theorem free_map {q : Pair Quad} (g : Quad →+* K) (h : guard q=true) :
    Free (g ∘ q) := by
  simp only [guard,Bool.and_eq_true,decide_eq_true_eq] at h
  refine ⟨by rw [Function.comp_apply,h.1.1,map_zero],?_⟩
  simpa only [map_sub,map_mul,Function.comp_apply] using (isUnit_iff_ne_zero.mpr h.2).map g

theorem lifted {f : Fin n ↪ Fin m} {v : Idx n → Quad} {x : State n Quad}
    (g : Quad →+* K) (d : Idx m → D)
    (ha : (red 103 ∘ d) ∘ ii f = g ∘ v)
    (off : ∀ i ∉ Set.range (ii f), red 103 (d i)=0)
    (s : Simple (fstA x) (diagonal v) x) (a : valid x=true) :
    ∃ (E : Frame n D) (y : State n D), red 103 ∘ y=g ∘ x ∧
      Witness (slot f D*E) (diagonal d) (carry (slot f D) y) := by
  let r := red 103
  obtain ⟨l,h,_,b,u⟩ := valid_ok a
  choose e t using fun i j => IsLocalRing.residue_surjective (g (fstA x i j))
  let E := of e
  have eqE : E.map r=(fstA x).map g := Matrix.ext t
  have sd := s.map g g.injective
  rw [diagonal_map (map_zero g),show (fun i => g (v i))=_ from ha.symm] at sd
  have se : Simple (E.map r) ((diagonal (d ∘ ii f)).map r) (g ∘ x) := by
    rw [eqE,diagonal_map (map_zero r)]
    exact sd
  obtain ⟨y,w,c⟩ := hensel (E:=E) (U:=diagonal (d ∘ ii f)) se
  refine ⟨E,y,w,⟨eq_carry f _ _ _ c.1,?_⟩,?_,?_⟩
  · have z : Simple (fstA (g ∘ x)) (diagonal ((r ∘ d) ∘ ii f)) (g ∘ x) := sd
    have k := (pad_simple f (d:=r ∘ d) off z (free_map g l) (free_map g h)).2
    intro bad
    apply k
    replace bad := congrArg r bad
    rw [RingHom.map_det,jac_map,Matrix.map_mul,slot_map,eqE,diagonal_map (map_zero r),
      carry_map,slot_map,show r ∘ y=g ∘ x from w,map_zero] at bad
    exact bad
  · change ((slot f D*E)ᵀ*(slot f D*fstA y)).det≠0
    rw [transpose_mul,Matrix.mul_assoc,← Matrix.mul_assoc (slot f D)ᵀ,slot_one,Matrix.one_mul]
    have p : (fstA y).map r=(fstA x).map g := congrArg fstA w
    intro bad
    replace bad := congrArg r bad
    rw [gram_map,eqE,p,← gram_map,b,det_one,map_one,map_zero] at bad
    exact one_ne_zero bad
  · change ((slot f D*sndB y)ᵀ*(slot f D*sndB y)).det≠0
    rw [transpose_mul,Matrix.mul_assoc,← Matrix.mul_assoc (slot f D)ᵀ,slot_one,Matrix.one_mul]
    have p : (sndB y).map r=(sndB x).map g := congrArg sndB w
    intro bad
    replace bad := congrArg r bad
    rw [gram_map,p,← gram_map,map_zero] at bad
    exact (map_ne_zero_iff g g.injective).mpr u bad

theorem carry_inj {R : Type} [CommRing R] (f : Fin n ↪ Fin m) {x y : State n R}
    (h : Z (carry (slot f R) x) = Z (carry (slot f R) y)) : Z x=Z y := by
  rw [Z_carry,Z_carry] at h
  have g := congrArg (fun M => (slot f R)ᵀ*M*slot f R) h
  simp only [Matrix.mul_assoc,slot_one,Matrix.mul_one,← Matrix.mul_assoc (slot f R)ᵀ
    (slot f R),Matrix.one_mul] at g
  exact g

theorem support (f : Fin n ↪ Fin m) {y : State n D} {x : State n Quad}
    (g : Quad →+* K) (w : red 103 ∘ y=g ∘ x) (a : valid x=true)
    (j : D →+* ℂ) (inj : Function.Injective j) (i : Fin m) :
    Present (j ∘ carry (slot f D) y) i ↔ i ∈ Set.range f := by
  have e : fstA (j ∘ carry (slot f D) y)=(slot f D*fstA y).map j := rfl
  constructor
  · rintro ⟨b,l,z⟩
    by_contra k
    have u : signIndex i b ∉ Set.range (ii f) := by
      rintro ⟨c,h⟩
      exact k ⟨origin c,by
        have t := congrArg origin h
        rw [origin_index] at t
        cases c <;> exact t⟩
    exact z (by rw [e,Matrix.map_apply,slot_off _ _ _ u,map_zero])
  · rintro ⟨b,rfl⟩
    have t (k : Idx n) (l : Fin 2) (z : fstA x k l ≠ 0) :
        fstA (j ∘ carry (slot f D) y) (ii f k) l ≠ 0 := by
      rw [e,Matrix.map_apply,slot_at,map_ne_zero_iff j inj]
      have h : red 103 (fstA y k l)=g (fstA x k l) :=
        congrFun w (.inr (.inl (k,l)))
      intro r
      rw [r,map_zero] at h
      exact (map_ne_zero_iff g g.injective).mpr z h.symm
    rcases (valid_ok a).2.2.1 b with (l|l)|(l|l)
    · exact ⟨true,0,t (.inl b) _ l⟩
    · exact ⟨true,1,t (.inl b) _ l⟩
    · exact ⟨false,0,t (.inr b) _ l⟩
    · exact ⟨false,1,t (.inr b) _ l⟩

end SP03.Series.Gauge.Plane
end

