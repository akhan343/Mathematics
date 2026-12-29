module
public import TR31.CurvePack
public import TR31.CubeAnchorTag

/-! Checking one edge between progressions. The geometry is separate
from the finite arithmetic test. All charges for deletions are explicit. -/
@[expose] public section
namespace TR31.CubeAnchor.Curve
open Cell (counts)

def StartOK (k : ℕ) (p : Curve) (j : Job) : Bool :=
  j == ⟨k,0,0,p.m,p.x,p.y,p.a,p.b,0,0,0,0,0⟩ && decide (p.u ≤ j.order)

theorem start_valid {k : ℕ} {p : Curve} {j : Job} (hk : 0 < k) (hj : j.checked)
    (ho : StartOK k p j) : p.Holds k 0 := by
  simp only [StartOK,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at ho
  obtain ⟨rfl,ho⟩ := ho
  simp only [Job.checked,Cell.Valid,Cell.height,ite_eq_left (ne_of_gt hk),
    ite_false,ne_eq,not_true_eq_false,add_zero] at hj
  simp only [Holds,M,X,Y,A,U,zero_mul,add_zero,show Nat.choose 0 2 = 0 from rfl]
  exact hj.down ho

theorem Job.two {j : Job} (hj : j.checked) (hh : j.h = 0) (hr : 0 < j.r)
    (hv : j.v = 0) (hw : j.w = 0) :
    Two j.k j.r j.f j.y j.b j.c j.start j.order := by
  unfold Job.checked Cell.Valid at hj
  rw [Cell.height,ite_eq_right (not_not.mpr hh),ite_eq_left (ne_of_gt hr)] at hj
  unfold Two Job.start Job.order
  simpa only [hh,hv,hw,add_zero] using hj

def EdgeOK (k : ℕ) (p q : Curve) (j : Job) (B G : Bag) : Prop :=
  j.k = k ∧ j.h = 0 ∧ 0 < j.r ∧ j.v = 0 ∧ j.w = 0 ∧
  p.m = q.m+j.r ∧ p.x = q.x+j.f ∧ p.y = q.y+j.y ∧
  j.c ≤ q.b ∧ p.b = q.b-j.c+j.b ∧
  j.z+B.z = q.m ∧ j.d+B.d = q.x ∧ j.e+B.e = q.y ∧
  G.z = H k ∧ G.d = q.ax ∧ G.e = q.ay ∧ p.ax = q.ax ∧ p.ay = q.ay ∧
  p.u + k*3*(q.a+j.c+(j.a+B.a)-p.a) ≤ q.u + (j.order+k*j.r*B.z) ∧
  p.du + k*3*(q.da+G.a-p.da) ≤ q.du + k*j.r*G.z

instance (k : ℕ) (p q : Curve) (j : Job) (B G : Bag) :
    Decidable (EdgeOK k p q j B G) := by unfold EdgeOK; infer_instance

variable {k : ℕ} {p q : Curve} {j : Job} {B G : Bag}

theorem EdgeOK.charge (h : EdgeOK k p q j B G) (t : ℕ) :
    p.U k t + k*3*(q.A k t+j.c+(j.a+B.a+t*G.a)-p.A k t) ≤
    q.U k t + (j.order+k*j.r*B.z+k*j.r*(t*G.z)) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,h₁,h₂⟩ := h
  have hy : q.A k t+j.c+(j.a+B.a+t*G.a)-p.A k t ≤
      (q.a+j.c+(j.a+B.a)-p.a) + t*(q.da+G.a-p.da) := by
    unfold A
    rw [Nat.mul_sub,Nat.mul_add]
    omega
  apply le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left (k*3) hy) _)
  unfold U
  have hz := Nat.add_le_add h₁ (Nat.mul_le_mul_left t h₂)
  convert Nat.add_le_add_right hz (t.choose 2*d2u k) using 1 <;> ring

theorem EdgeOK.lift (h : EdgeOK k p q j B G) (hj : j.checked)
    (hb : Pump k j.r j.f j.y B) (hg : Pump k j.r j.f j.y G)
    (t : ℕ) (hq : q.Holds k t) : p.Holds k t := by
  have cost := h.charge t
  obtain ⟨hk,hh,hr,hv,hw,hm,hx,hy,hc,ht,hz,hd,he,gz,gd,ge,hax,hay,_,_⟩ := h
  have Z := Job.two hj hh hr hv hw
  rw [hk] at Z
  have amp := (Pump.mul hg t) _ _ _ _ (hb _ _ _ _ Z)
  let R := j.order+k*j.r*B.z+k*j.r*(t*G.z)
  let a := j.a+B.a+t*G.a
  have right : W (Cell.cuts k j.r 0) 2 (k+q.M k t+j.r)
      (counts j.f j.y a j.b j.c (q.X k t) (q.Y k t) 0 0) R := by
    unfold Two at amp
    simp only [plus,times,Job.start,hz,hd,he,gz,gd,ge] at amp
    simpa only [a,R,M,X,Y,gz,add_assoc,add_comm,add_left_comm] using amp
  have left : W (Cell.cuts k j.r 0) 1 (k+q.M k t)
      (counts (q.X k t) (q.Y k t) (q.A k t) q.b 0 0 0 0 0) (q.U k t) :=
    W.reindex hq (by intro i hi; interval_cases i <;> rfl)
  have joined := glue_tag (k := j.r) (Cell.mono k j.r 0) rfl rfl (fun _ => rfl) rfl
    hc left right
  have T := joined.reindex (e' := Cell.cuts k 0 0) (by
    intro i hi; interval_cases i <;> rfl)
  have hn : k+p.M k t = k+q.M k t+j.r := by unfold M; omega
  unfold Holds
  rw [hn]
  apply W.down (W.delete T 1 0 k (q.A k t+j.c+a-p.A k t) (by decide)
    (by simp [Cell.cuts]) ?_)
  · change p.U k t ≤ q.U k t+R-k*3*(q.A k t+j.c+a-p.A k t)
    exact Nat.le_sub_of_add_le cost
  intro i hi r
  interval_cases i <;> fin_cases r <;>
    simp [tagJoin,counts,X,Y,ht,hax,hay] <;> omega

end TR31.CubeAnchor.Curve
