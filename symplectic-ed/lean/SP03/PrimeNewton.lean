module
public import SP03.PrimeNormalize

/-! Newton corrections over the nondiscrete valuation ring of the completed
algebraic closure. An entry of the starting residual determines the step sizes. -/
@[expose] public section
noncomputable section
namespace SP03.PrimeFiber
open Matrix PrimeLift
variable {m p : ℕ} [Fact p.Prime]


open Filter Topology

variable {U A : Mat m (O p)} {x : O p}

def Approx (U A : Mat m (O p)) (x : O p) (n : ℕ) (B : Mat m (O p)) :=
  (red p).mapMatrix B = (red p).mapMatrix A ∧
    ∃ Q, eqs U B = x^(n+1) • Q

theorem corrections (z : red p x = 0)
    (s : (jac ((red p).mapMatrix U) ((red p).mapMatrix A)).det ≠ 0)
    (e : ∃ Q, eqs U A = x • Q) :
    ∃ Z : ℕ → Mat m (O p), Z 0 = A ∧ (∀ n, Approx U A x n (Z n)) ∧
      ∀ n, ∃ H, Z (n+1) = Z n + x^(n+1) • H := by
  let P n := {B // Approx U A x n B}
  have step (n : ℕ) (B : P n) : ∃ C : P (n+1), ∃ H, C.val=B.val+x^(n+1) • H := by
    obtain ⟨r,Q,g⟩ := B.property
    obtain ⟨H,t⟩ := solve (A:=B.val) (U:=U) (by rwa [r]) (-Q)
    refine ⟨⟨B.val+x^(n+1) • H,?_,?_⟩,H,rfl⟩
    · rw [map_add,scale_map,map_pow,z,zero_pow (by omega),zero_smul,add_zero,r]
    · refine ⟨x^n • quadratic H, ?_⟩
      rw [expansion,g,t,smul_neg,add_neg_cancel,zero_add,smul_smul,← pow_add,← pow_mul]
      congr 2
      omega
  choose nextZ h using step
  let W : ∀ n, P n := Nat.rec ⟨A,rfl,by simpa using e⟩ nextZ
  exact ⟨fun n => (W n).val,rfl,fun n => (W n).property,fun n => h n (W n)⟩

theorem limit_entry (z : red p x = 0) (b : ℕ → O p)
    (d : ∀ n, ∃ h, b (n+1) = b n + x^(n+1)*h) :
    ∃ y : O p, Tendsto (fun n => inc p (b n)) atTop (𝓝 (inc p y)) ∧ red p y = red p (b 0) := by
  let f n := inc p (b n)
  let r := ‖inc p x‖
  have lo : 0 ≤ r := norm_nonneg _
  have hi : r < 1 := (small x).mp z
  have diff (n : ℕ) : ‖f (n+1)-f n‖ ≤ r*r^n := by
    obtain ⟨h,e⟩ := d n
    unfold f
    rw [e,map_add,add_sub_cancel_left,map_mul,map_pow,norm_mul,norm_pow,pow_succ']
    exact mul_le_of_le_one_right (by positivity) (bound h)
  have c : CauchySeq f := cauchySeq_of_le_geometric r r hi (fun n => by
    rw [dist_comm,dist_eq_norm]; exact diff n)
  obtain ⟨y,t⟩ := cauchySeq_tendsto_of_complete c
  have u : ‖y‖ ≤ 1 := le_of_tendsto t.norm (Eventually.of_forall fun n => bound _)
  let w : O p := ⟨y,(mem_iff _).mpr u⟩
  have bnd (n : ℕ) : ‖f n - f 0‖ ≤ r := by
    induction n with
    | zero => simpa using lo
    | succ n ih =>
      rw [← sub_add_sub_cancel (f (n+1)) (f n) (f 0)]
      exact (PadicComplex.isNonarchimedean _ _ _).trans
        (max_le ((diff n).trans (mul_le_of_le_one_right lo (pow_le_one₀ lo hi.le))) ih)
  refine ⟨w,t,sub_eq_zero.mp ?_⟩
  rw [← map_sub,small,map_sub]
  exact lt_of_le_of_lt (le_of_tendsto (t.sub tendsto_const_nhds).norm
    (Eventually.of_forall bnd)) hi

theorem vanish (z : red p x = 0) (b : ℕ → O p) (d : ∀ n, ∃ h, b n = x^(n+1)*h) :
    Tendsto (fun n => inc p (b n)) atTop (𝓝 0) := by
  have hi := (small x).mp z
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero (fun _ => norm_nonneg _) (g:=fun n => ‖inc p x‖^n) (fun n => ?_)
    (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hi)
  obtain ⟨h,e⟩ := d n
  rw [e,map_mul,map_pow,norm_mul,norm_pow,pow_succ]
  exact (mul_le_of_le_one_right (by positivity) (bound h)).trans
    (mul_le_of_le_one_right (by positivity) hi.le)
theorem continued (W : Mat m ℂ_[p]) (i j : Idx m) :
    Continuous fun M : Mat m ℂ_[p] => eqs W M i j := by
  simp only [eqs,Matrix.mul_apply,Matrix.add_apply,Matrix.sub_apply,Matrix.transpose_apply]
  fun_prop

theorem full_lift {X : Mat m (k p)} (s : Simple ((red p).mapMatrix U) X) :
    ∃! Y : Mat m (O p), (red p).mapMatrix Y = X ∧ eqs U Y = 0 := by
  choose a r using fun i j => IsLocalRing.residue_surjective (X i j)
  let B : Mat m (O p) := of a
  have re : (red p).mapMatrix B = X := Matrix.ext r
  have ex : ∃ Y : Mat m (O p), (red p).mapMatrix Y = X ∧ eqs U Y = 0 := by
    by_cases ez : eqs U B = 0
    · exact ⟨B,re,ez⟩
    obtain ⟨i,j,Q,_,_,e⟩ := factor ez
    let w := eqs U B i j
    have z : red p w = 0 := by
      have u : (red p).mapMatrix (eqs U B)=0 := by rw [eqs_map,re,s.1]
      exact congrArg (fun M : Mat m (k p) => M i j) u
    obtain ⟨Z,h,g,d⟩ := corrections (A:=B) (U:=U) z (by rw [re]; exact s.2) ⟨Q,e⟩
    have l (a b) (n : ℕ) : ∃ f, Z (n+1) a b = Z n a b + w^(n+1)*f := by
      obtain ⟨H,t⟩ := d n
      exact ⟨H a b,by rw [t]; rfl⟩
    choose y lim res using fun a b => limit_entry z (fun n => Z n a b) (l a b)
    let Y : Mat m (O p) := of y
    have t : Tendsto (fun n => (inc p).mapMatrix (Z n)) atTop (𝓝 ((inc p).mapMatrix Y)) :=
      tendsto_pi_nhds.mpr fun a => tendsto_pi_nhds.mpr (lim a)
    refine ⟨Y,Matrix.ext fun a b => ?_,Matrix.ext fun a b => ?_⟩
    · rw [← re,← h]
      exact res a b
    · have u := ((continued ((inc p).mapMatrix U) a b).tendsto _).comp t
      simp only [Function.comp_def,← eqs_map] at u
      have q := vanish z (fun n => eqs U (Z n) a b) (fun n => by
        obtain ⟨D,f⟩ := (g n).2
        exact ⟨D a b,by rw [f]; rfl⟩)
      exact (show Function.Injective (inc p) from Subtype.val_injective)
        ((tendsto_nhds_unique u q).trans (map_zero _).symm)
  obtain ⟨Y,t,a₀⟩ := ex
  exact ⟨Y,⟨t,a₀⟩,fun A h => unique a₀ h.2 (h.1.trans t.symm) (by rw [t]; exact s.2)⟩

end SP03.PrimeFiber
