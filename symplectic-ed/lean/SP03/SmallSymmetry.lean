module
public import SP03.SmallComparison
public import SP03.MatchingTransfer

/-! Changing the sign of the middle involution and transporting back
to the same independent direction. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Small
open Matrix
variable {m : ℕ} {U Z R : ComplexMat m} {i j : ℕ}

theorem score_trace (Z : ComplexMat m) : score Z = (middle Z).trace := by
  rw [score,show (flipJ Z)ᵀ= -sharp Z by simp [flipJ,sharp,Matrix.mul_assoc],
    neg_mul,middle,rot,mul_neg]

theorem transform (s : Sp R) (r : rot R= -R) (h : Stationary U Z) :
    Stationary (R*U) (R*Z) ∧ score (R*Z)= -score Z := by
  have b : bracket (R*Z) (R*U)=bracket Z U := by
    rw [bracket,bracket,sharp_mul,sharp_mul,Matrix.mul_assoc,← Matrix.mul_assoc (sharp R),
      sharp_sp.mp s,one_mul,Matrix.mul_assoc (sharp U),← Matrix.mul_assoc (sharp R),
      sharp_sp.mp s,one_mul]
  have t : middle (R*Z) = -middle Z := by
    rw [middle,middle,sharp_mul,rot_mul,r,neg_mul,mul_neg,Matrix.mul_assoc,
      ← Matrix.mul_assoc (sharp R),sharp_sp.mp s,one_mul]
  refine ⟨⟨sp_mul s h.sp,?_,by rw [b,h.left],?_⟩,by rw [score_trace,score_trace,t,trace_neg]⟩
  · have a := h.zero
    rw [base_middle] at a
    rw [base_middle,t,adj_neg,sub_eq_zero,neg_inj,sub_eq_zero.mp a,sharp_sharp]
    exact (sub_eq_zero.mp a).symm
  · rw [b,wall_middle,t,adj_neg,← neg_add,← wall_middle,cm,neg_mul,mul_neg]
    have c := h.right
    rw [cm,sub_eq_zero] at c
    rw [c,sub_self]

theorem mapped (f : ℂ ≃+* ℂ) (h : Stationary U Z) :
    Stationary (f.mapMatrix U) (f.mapMatrix Z) ∧ score (f.mapMatrix Z)=f (score Z) := by
  have adj (A : ComplexMat m) : f.mapMatrix (sharp A)=sharp (f.mapMatrix A) :=
    map_sharp f.toRingHom A
  have r (A : ComplexMat m) : f.mapMatrix (rot A)=rot (f.mapMatrix A) := by
    rw [rot,rot,map_neg]; exact congrArg Neg.neg (map_flip f.toRingHom A)
  refine ⟨⟨?_,?_,?_,?_⟩,?_⟩
  · rw [sharp_sp,← adj,← map_mul,sharp_sp.mp h.sp,map_one]
  · simpa only [base,bracket,map_sub,map_mul,adj,r,map_zero] using congrArg f.mapMatrix h.zero
  · simpa only [even,bracket,map_add,map_sub,map_mul,adj,r,map_zero] using congrArg f.mapMatrix h.left
  · simpa only [cm,wall,odd,bracket,map_sub,map_add,map_mul,adj,r,map_zero] using congrArg f.mapMatrix h.right
  rw [score_trace,score_trace,show f (middle Z).trace=(f.mapMatrix (middle Z)).trace from
    AddMonoidHom.map_trace f.toRingHom (middle Z),middle,middle,map_mul,adj,r]

def exchange (m : ℕ) := Complex.I • Stein.Q m

theorem exchange_props (m : ℕ) : Sp (exchange m) ∧ rot (exchange m)= -exchange m := by
  have q : rot (Stein.Q m)= -Stein.Q m := by
    have x : std m ℂ * Stein.Q m = -(Stein.Q m*std m ℂ) := by
      rw [Stein.QJ,Stein.JQ,neg_neg]
    rw [rot,flipJ,x,neg_mul,Matrix.mul_assoc,std_square,mul_neg,mul_one,neg_neg]
  have k : sharp (Stein.Q m)= -Stein.Q m := by rw [sharp,Stein.Qt]; exact q
  rw [exchange,sharp_sp,sharp_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,Complex.I_mul_I,
    k,neg_mul,Stein.QQ,neg_one_smul,neg_neg,rot_smul,q,smul_neg]
  exact ⟨rfl,rfl⟩

theorem exchange_free (a : AlgebraicIndependent ℚ (flat U)) :
    AlgebraicIndependent ℚ (flat (exchange m*U)) := by
  apply Matching.dense_data a
  intro d t
  have q : d Complex.I=0 := by
    have b := congrArg d Complex.I_mul_I
    rw [Derivation.leibniz,map_neg,show d 1=0 by simp,neg_zero,smul_eq_mul] at b
    exact (mul_eq_zero.mp (add_self_eq_zero.mp b)).resolve_left Complex.I_ne_zero
  have k : md d (exchange m) = 0 := by
    ext i j
    rcases i with i|i <;> rcases j with j|j <;>
      simp [md,exchange,Stein.Q,Matrix.one_apply,mul_ite] <;> split <;> simp [q]
  have y : md d (exchange m*U)=0 := Matrix.ext fun i j => t (i,j)
  rw [md_mul,k,Matrix.zero_mul,zero_add] at y
  have g := congrArg (sharp (exchange m)* ·) y
  rw [← Matrix.mul_assoc,sharp_sp.mp (exchange_props m).1,one_mul,Matrix.mul_zero] at g
  exact fun i => congrArg (fun A => A i.1 i.2) g

theorem reverse_le (a : AlgebraicIndependent ℚ (flat U)) (p : level m j= -level m i) :
    strata U i ≤ strata U j := by
  obtain ⟨f,k⟩ := conjugate (exchange_free a) a
  have g : f.mapMatrix (exchange m*U)=U := Matrix.ext fun i j => k (i,j)
  let T (Z : ComplexMat m) := f.mapMatrix (exchange m * Z)
  have tr (x : Limits U) : Stationary U (T x.val) ∧ score (T x.val) = -f (score x.val) := by
    obtain ⟨t,h⟩ := transform (exchange_props m).1 (exchange_props m).2 x.property
    have b := mapped f t
    rw [g,h,map_neg] at b
    exact b
  let F (x : {z : Limits U // score z.val=level m i}) :
      {z : Limits U // score z.val=level m j} :=
    ⟨⟨T x.val.val,(tr x.val).1⟩,by
      change score (T x.val.val)=_
      rw [(tr x.val).2,x.property,p]; simp [level,show f 4=4 from map_ofNat f 4,
        show f 2=2 from map_ofNat f 2]⟩
  have u : IsUnit (exchange m) := isUnit_of_mul_isUnit_right
    (show IsUnit (sharp (exchange m)*exchange m) by rw [sharp_sp.mp (exchange_props m).1]; exact isUnit_one)
  let := finite_limits a
  apply Nat.card_le_card_of_injective F
  intro x y h
  apply Subtype.ext
  apply Subtype.ext
  apply u.mul_left_cancel
  apply f.mapMatrix.injective
  exact congrArg (fun q => q.val.val) h

theorem mirror (a : AlgebraicIndependent ℚ (flat U)) (k : i+j=m) :
    strata U i = strata U j := by
  have h : level m j= -level m i := by rw [level,level,← k,Nat.cast_add]; ring
  exact le_antisymm (reverse_le a h) (reverse_le a (by rw [h,neg_neg]))

theorem direction_independent {V : ComplexMat m} (a : AlgebraicIndependent ℚ (flat U))
    (b : AlgebraicIndependent ℚ (flat V)) (i : ℕ) : strata U i=strata V i := by
  suffices l : ∀ {A B : ComplexMat m}, AlgebraicIndependent ℚ (flat A) →
      AlgebraicIndependent ℚ (flat B) → strata A i ≤ strata B i from
    le_antisymm (l a b) (l b a)
  intro A B c d
  obtain ⟨f,k⟩ := conjugate c d
  have g : f.mapMatrix A=B := Matrix.ext fun i j => k (i,j)
  have tr (x : Limits A) : Stationary B (f.mapMatrix x.val) ∧
      score (f.mapMatrix x.val) = f (score x.val) := by
    have w := mapped f x.property
    rwa [g] at w
  let F (x : {z : Limits A // score z.val=level m i}) :
      {z : Limits B // score z.val=level m i} :=
    ⟨⟨f.mapMatrix x.val.val,(tr x.val).1⟩,by
      change score (f.mapMatrix x.val.val)=_
      rw [(tr x.val).2,x.property]; simp [level,show f 4=4 from map_ofNat f 4,
        show f 2=2 from map_ofNat f 2]⟩
  let := finite_limits d
  apply Nat.card_le_card_of_injective F
  intro x y h
  apply Subtype.ext
  apply Subtype.ext
  apply f.mapMatrix.injective
  exact congrArg (fun q => q.val.val) h

theorem four_split {V : ComplexMat 4} (a : AlgebraicIndependent ℚ (flat V)) :
    rest V = 2*strata V 1 + strata V 2 + poles V 2 + poles V 3 + poles V 4 := by
  rw [rest,← mirror (i:=1) (j:=3) a rfl]
  omega

theorem comparison {V : ComplexMat 4} (a : AlgebraicIndependent ℚ (flat V)) (v : Flags.Choices V) :
    Merge.Integral v ↔ 2*strata V 1 + strata V 2 + poles V 2 + poles V 3 + poles V 4=31360 := by
  rw [integral_iff a v,four_split a]

end SP03.Series.Small
end
