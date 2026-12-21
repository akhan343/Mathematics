module
public import SP03.SmallProjection

/-! On a residue class at a stationary point the added equations do
not introduce solutions, even with fractional ramification. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Small
open Matrix
variable {m : ℕ} {K : Type} [Field K] [CharZero K]
    {A V M : Mat m K} {U Z W : ComplexMat m} {X Y : Mat m F} {q : ℚ}

theorem raw_iff {t : K} : critical (t • V) (flipJ A) ↔ Sp A ∧ raw t V A=0 := by
  have k : raw t V A=bracket A (t • V - flipJ A) := by
    rw [raw,base,rot,sub_eq_add_neg,br_add,br_smul,add_comm]
  rw [k,bracket,sub_eq_zero]
  constructor
  · intro c
    have a := sp_flip c.1
    rw [flip_flip] at a
    have v := linear_forward (show linearCrit (t • V - flipJ A) (flipJ A) from c) 1
    rw [one_smul,flip_flip] at v
    exact ⟨a,v⟩
  rintro ⟨s,b⟩
  change linearCrit (t • V - flipJ A) (flipJ A)
  apply linear_of_self (s:=(1:K)) one_ne_zero s
  rw [one_smul]; exact b

theorem forced {t : K} (n : t ≠ 0) (c : critical (t • V) (flipJ A)) :
    even (bracket A V) = 0 ∧ cm (wall A) (odd (bracket A V)) = 0 := by
  obtain ⟨s,k⟩ := raw_iff.mp c
  have z : base A= -(t • bracket A V) := eq_neg_of_add_eq_zero_left k
  have h := cm_base s
  have r := rot_base A
  rw [z,rot_neg,rot_smul,neg_neg] at r
  have d : even (bracket A V) = 0 := by
    apply (smul_eq_zero.mp (show t • even (bracket A V)=0 by
      rw [even,smul_add,← r,neg_add_cancel])).resolve_left n
  rw [z,odd,rot_neg,rot_smul,show - (t • bracket A V) - - (t • rot (bracket A V)) =
    -(t • odd (bracket A V)) by rw [odd,smul_sub]; abel,cm_neg,cm_smul,neg_eq_zero] at h
  exact ⟨d,(smul_eq_zero.mp h).resolve_left n⟩

theorem complete_split (r : Reflect M) {t : K} :
    complete t V M A = 0 ↔ Sp A ∧ raw t V A + fixup M A (bracket A V) = 0 := by
  let W := raw t V A + fixup M A (bracket A V)
  have k : sharp W= -W := by
    simp only [W,raw,base,sharp_add,sharp_smul,adj_bracket,smul_neg,
      adj_fixup r _ (adj_bracket _ _)]; abel
  constructor
  · intro h
    change gramErr A+W=0 at h
    have e := congrArg sharp h
    rw [sharp_add,k,sharp_zero,show sharp (gramErr A)=gramErr A by simp [gramErr]] at e
    have j : gramErr A = 0 := double_zero (by
      rw [show gramErr A+gramErr A=(gramErr A+W)+(gramErr A+ -W) by abel,h,e,zero_add])
    rw [j,zero_add] at h
    exact ⟨sharp_sp.mpr (sub_eq_zero.mp j),h⟩
  rintro ⟨x,y⟩
  rw [complete,gramErr,sharp_sp.mp x,sub_self,y,zero_add]

namespace initial
theorem cmR (x : initial q X Z) (y : initial 0 Y W) : initial q (cm X Y) (cm Z W) :=
  (x.right y).sub (y.left x)
theorem cmL (x : initial 0 X Z) (y : initial q Y W) : initial q (cm X Y) (cm Z W) :=
  (x.left y).sub (y.right x)
theorem wall' (x : initial 0 X Z) : initial 0 (wall X) (wall Z) :=
  (x.adj.right x.rotate).plus (x.rotate.adj.right x)
theorem eight' (x : initial q X Z) : initial q (eight X) (eight Z) := x.twice.twice.twice
theorem middle' (x : initial 0 X Z) : initial 0 (middle X) (middle Z) :=
  x.adj.right x.rotate
theorem part' (x : initial 0 X Z) (y : initial q Y W) :
    initial q (partK X Y) (partK Z W) := y.odd'.plus ((x.left y.odd').right x)
theorem fix {B : Mat m F} {D : ComplexMat m} (x : initial 0 X Z) (y : initial 0 Y W)
    (b : initial q B D) : initial q (fixup X Y B) (fixup Z W D) :=
  b.even'.eight'.plus (x.cmL (y.wall'.cmL b.odd'))
end initial

theorem residue_stationary (x : over Z X) (c : critical (scale (datum U)) (flipJ X)) :
    Stationary U Z := by
  have p : initial 0 X Z := x
  have b := p.br (initial.const U)
  obtain ⟨s,g⟩ := raw_iff.mp c
  obtain ⟨l,r⟩ := forced nonzero c
  have a := (p.adj.right p).2
  have k := ((p.br p.rotate).plus b.drop).2
  have j := b.even'.2
  have t := (p.wall'.cmL b.odd').2
  rw [sharp_sp.mp s,initial.one.2] at a
  rw [raw,base] at g
  rw [g,part_zero,add_zero] at k
  rw [l,part_zero] at j
  rw [r,part_zero] at t
  exact ⟨sharp_sp.mpr a.symm,k.symm,j.symm,t.symm⟩

theorem data_reflect {M : ComplexMat m} (r : Reflect M) : Reflect (datum M) := by
  refine ⟨by rw [← data_adj,r.adj],?_,by rw [← data_mul,r.sq,data_one]⟩
  have k := congrArg datum r.stable
  rw [rot,show datum (-flipJ M) = -datum (flipJ M) from
    map_neg (HahnSeries.C : ℂ →+* F).mapMatrix _,data_flip] at k
  exact k

omit [CharZero K] in
theorem partK_neg (A B : Mat m K) : partK A (-B) = -partK A B := by
  rw [partK,partK,odd,odd,rot_neg,show -B - -rot B = -(B-rot B) by abel,mul_neg,neg_mul]; abel

omit [CharZero K] in
theorem sn (t : K) (A : Mat m K) : t • A + t • -A = 0 := by rw [smul_neg,add_neg_cancel]

def mixed (U Z : ComplexMat m) := complete parameter (datum U) (datum (middle Z))

theorem exact_mixed (h : Stationary U Z) (x : over Z X) :
    mixed U Z X=0 ↔ critical (scale (datum U)) (flipJ X) := by
  let M := datum (middle Z)
  have r : Reflect M := data_reflect (reflected h)
  rw [mixed,complete_split r]
  constructor
  · rintro ⟨s,k⟩
    apply raw_iff.mpr
    refine ⟨s,?_⟩
    let D := raw parameter (datum U) X
    have g : D= -fixup M X (bracket X (datum U)) := eq_neg_of_add_eq_zero_left k
    have i : partK M D=0 := by
      rw [g,partK_neg,fixup_image r,neg_zero]
    have j : fixup M X D + parameter • D = 0 := by
      change fixup M X (raw _ _ _) + parameter • D=0
      rw [fixup_raw s,g,sn]
    by_contra bad
    obtain ⟨q,b,n⟩ := leading bad
    have d : initial q D (part q D) := ⟨b,rfl⟩
    have u := initial.const (middle Z)
    have k₁ := (u.part' d).2
    have k₂ := ((u.fix (show initial 0 X Z from x) d).plus d.drop).2
    change part q (partK M D)=_ at k₁
    change part q (fixup M X D + parameter • D)=_ at k₂
    rw [i,part_zero] at k₁
    rw [j,part_zero,add_zero] at k₂
    have y := partition h (part q D)
    rw [← k₁,← k₂,four_eq,smul_zero,zero_add] at y
    exact n ((smul_eq_zero.mp y.symm).resolve_left (by norm_num))
  intro c
  obtain ⟨s,t⟩ := raw_iff.mp c
  obtain ⟨l,g⟩ := forced nonzero c
  exact ⟨s,by rw [t,fixup,l,g,cm_zero]; simp only [eight,four,boost,zero_add]⟩

end SP03.Series.Small
end
