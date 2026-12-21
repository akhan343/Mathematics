module
public import SP03.FlowFreeRun

/-! Correctness of Gaussian integer arithmetic for simultaneous right inverses. -/
@[expose] public section
noncomputable section
namespace SP03.FlowFree

def val (x : Gaussian) : ℂ :=
  ((x.a:ℂ) - x.b) + ((x.c:ℂ) - x.d) * Complex.I

def Represents (i : ℕ) (x : Tape) (z : ℂ) : Prop :=
  ∃ a b c d : ℕ, At i x.a a ∧ At i x.b b ∧ At i x.c c ∧ At i x.d d ∧ val ⟨a,b,c,d⟩=z

theorem val_zero : val 0 = 0 := by
  change val ⟨0,0,0,0⟩ = 0
  simp [val]

theorem val_add (x y : Gaussian) : val (x+y) = val x + val y := by
  change val ⟨x.a+y.a,x.b+y.b,x.c+y.c,x.d+y.d⟩ = _
  simp only [val,Nat.cast_add]
  ring

theorem val_neg (x : Gaussian) : val (-x) = -val x := by
  change val ⟨x.b,x.a,x.d,x.c⟩ = _
  unfold val
  ring

theorem val_sub (x y : Gaussian) : val (x-y) = val x - val y := by
  rw [sub_eq_add_neg (val x),← val_neg]
  exact val_add _ _

theorem val_mix (x y : Gaussian) : val (mix x y) = val x * val y := by
  simp only [val,mix,smul_eq_mul,Nat.cast_add,Nat.cast_mul]
  ring_nf
  rw [Complex.I_sq]
  ring

variable {i : ℕ} {x y : Tape} {z w : ℂ}
theorem Represents.zero (i : ℕ) : Represents i 0 0 :=
  ⟨0,0,0,0,At.zero i,At.zero i,At.zero i,At.zero i,val_zero⟩

theorem Represents.add (h : Represents i x z) (k : Represents i y w) :
    Represents i (x+y) (z+w) := by
  obtain ⟨a,b,c,d,A,B,C,D,rfl⟩ := h
  obtain ⟨e,f,g,j,E,F,G,J,rfl⟩ := k
  exact ⟨_,_,_,_,A.add E,B.add F,C.add G,D.add J,val_add ⟨a,b,c,d⟩ ⟨e,f,g,j⟩⟩

theorem Represents.neg (h : Represents i x z) : Represents i (-x) (-z) := by
  obtain ⟨a,b,c,d,A,B,C,D,rfl⟩ := h
  exact ⟨_,_,_,_,B,A,D,C,val_neg ⟨a,b,c,d⟩⟩

theorem Represents.sub (h : Represents i x z) (k : Represents i y w) :
    Represents i (x-y) (z-w) := by
  rw [sub_eq_add_neg z w]
  exact h.add k.neg

theorem Represents.mix (x : Gaussian) (h : Represents i y z) :
    Represents i (FlowFree.mix x y) (val x * z) := by
  obtain ⟨a,b,c,d,A,B,C,D,rfl⟩ := h
  exact ⟨_,_,_,_,
    (((A.mul x.a).add (B.mul x.b)).add (D.mul x.c)).add (C.mul x.d),
    (((B.mul x.a).add (A.mul x.b)).add (C.mul x.c)).add (D.mul x.d),
    (((C.mul x.a).add (D.mul x.b)).add (A.mul x.c)).add (B.mul x.d),
    (((D.mul x.a).add (C.mul x.b)).add (B.mul x.c)).add (A.mul x.d),
    val_mix x ⟨a,b,c,d⟩⟩

theorem val_bound (x : Gaussian) {r : ℝ} (a : |(x.a:ℝ)-x.b| ≤ r)
    (b : |(x.c:ℝ)-x.d| ≤ r) : ‖val x‖ ≤ r+r := by
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  simpa [val] using add_le_add a b

theorem small_ok {x : Gaussian} (h : small x) : ‖val x‖ ≤ (2:ℝ)^178 := by
  simp only [small,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨a,b⟩,c⟩,d⟩ := h
  have e {s t : ℕ} (u : s ≤ t+2^177) (v : t ≤ s+2^177) :
      |(s:ℝ)-t| ≤ (2:ℝ)^177 := by
    have i : (s:ℝ) ≤ t + (2:ℝ)^177 := by exact_mod_cast u
    have j : (t:ℝ) ≤ s + (2:ℝ)^177 := by exact_mod_cast v
    rw [abs_le]; constructor <;> linarith only [i,j]
  exact (val_bound x (e a b) (e c d)).trans (by norm_num)

theorem Represents.tiny (t : Represents i x z) (l : i<64) (h : FlowFree.tiny x) :
    ‖z‖ ≤ (2:ℝ)^166 := by
  obtain ⟨a,b,c,d,A,B,C,D,rfl⟩ := t
  rw [FlowFree.tiny,Bool.and_eq_true] at h
  exact (val_bound ⟨a,b,c,d⟩ (A.small B h.1 l) (C.small D h.2 l)).trans (by norm_num)
end SP03.FlowFree

