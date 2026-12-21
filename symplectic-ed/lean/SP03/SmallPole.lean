module
public import SP03.SmallWedge

/-! A rank-one leading matrix is impossible at an independent direction. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Small
open Matrix Ray Gauge.Plane.Pole
variable {m : ℕ} {A B : Col m} {U W : ComplexMat m}

theorem factor_null (b : B≠0) (g : (A*Bᵀ)ᵀ*(A*Bᵀ)=0) : Aᵀ*A=0 := by
  rw [transpose_mul,transpose_transpose,← Matrix.mul_assoc,Matrix.mul_assoc B Aᵀ,
    singleton,Matrix.smul_mul] at g
  have k : B*Bᵀ≠0 := by
    intro t
    apply b
    ext i j
    have r := congrArg (fun Y => Y i i) t
    rw [Matrix.mul_apply,Fintype.sum_unique,transpose_apply,Matrix.zero_apply] at r
    rw [Subsingleton.elim j 0]
    exact (mul_self_eq_zero.mp r)
  exact diagOne _ ((smul_eq_zero.mp g).resolve_right k)

theorem moving_factor (a : A≠0) (b : B≠0) (g : (A*Bᵀ)ᵀ*(A*Bᵀ)=0)
    (o : Orth Uᵀ (A*Bᵀ)ᵀ) (d : Derivation ℚ ℂ ℂ) :
    pairing U (A.map d * Bᵀ)=0 := by
  have h := anti_orbit o
  rw [transpose_transpose,transpose_transpose,transpose_mul] at h
  have n : A*(U*B)ᵀ-(U*B)*Aᵀ=A*Bᵀ*Uᵀ-U*(B*Aᵀ) := by
    rw [transpose_mul,Matrix.mul_assoc A,Matrix.mul_assoc U]
  have k := wedge_velocity (B:=U*B) a (factor_null b g) (by rw [n]; exact h) d
  rw [pairing,← Matrix.mul_assoc,trace_mul_comm,← Matrix.mul_assoc,← transpose_mul,k,trace_zero]

theorem moving_product (a : A≠0) (b : B≠0)
    (g : (A*Bᵀ)ᵀ*(A*Bᵀ)=0) (u : (B*Aᵀ)ᵀ*(B*Aᵀ)=0)
    (l : Orth U (A*Bᵀ)) (r : Orth Uᵀ (A*Bᵀ)ᵀ) (d : Derivation ℚ ℂ ℂ) :
    pairing U (md d (A*Bᵀ)) = 0 := by
  have i := moving_factor a b g r d
  have j := moving_factor (U:=Uᵀ) b a u
    (by rw [transpose_mul,transpose_transpose,transpose_transpose]; exact l) d
  have j' : pairing U (A * (B.map d)ᵀ) = 0 := by
    rw [pairing,← trace_transpose,transpose_mul,transpose_mul,transpose_transpose,
      transpose_transpose,trace_mul_comm]
    rw [pairing,transpose_transpose] at j
    exact j
  have tr : Bᵀ.map d=(B.map d)ᵀ := rfl
  rw [md,rect_leibniz,tr,pairing,Matrix.mul_add,trace_add,
    show (Uᵀ*(A.map d*Bᵀ)).trace=0 from i,zero_add]
  exact j'

theorem recognize (a : AlgebraicIndependent ℚ (flat U)) (v : pairing W U = 0)
    (p : ∀ d : Derivation ℚ ℂ ℂ, pairing U (md d W)=0) : W=0 := by
  ext i j
  obtain ⟨d,s⟩ := independent_free a (flat (Matrix.single i j 1))
  have q : md d U=Matrix.single i j 1 := Matrix.ext fun k l => s (k,l)
  have v' := congrArg d v
  rw [md_pairing,pairing_swap (md d W),p,zero_add,map_zero,q,pairing,
    trace_mul_comm,trace_single_mul,one_smul,transpose_apply] at v'
  exact v'

theorem product_of_rank (w : central 0 W) (l : Orth U W) (r : Orth Uᵀ Wᵀ)
    (n : W≠0) (h : W.rank=1) (d : Derivation ℚ ℂ ℂ) : pairing U (md d W)=0 := by
  have g := (central_small h).mp w
  simp only [zero_sub,transpose_neg,Matrix.neg_mul,neg_eq_zero] at g
  obtain ⟨A,C,y⟩ := W.exists_eq_mul_of_rank_le (show W.rank ≤ 1 from h.le)
  let B : Col m := Cᵀ
  have t : W=A*Bᵀ := by rw [show B=Cᵀ from rfl,transpose_transpose,y]
  have u : Wᵀ=B*Aᵀ := by rw [t,transpose_mul,transpose_transpose]
  have aa : A≠0 := fun e => n (by rw [t,e,Matrix.zero_mul])
  have bb : B≠0 := fun e => n (by rw [t,e,transpose_zero,Matrix.mul_zero])
  rw [t]
  exact moving_product aa bb (by rw [← t]; exact g.1)
    (by rw [← u,transpose_transpose]; exact g.2) (by rwa [← t]) (by rwa [← t]) d

private theorem two_le (s : ℕ) (p : s≠0) (q : s≠1) : 2≤s := by omega

theorem rank_bound (a : AlgebraicIndependent ℚ (flat U)) (w : central 0 W)
    (l : Orth U W) (r : Orth Uᵀ Wᵀ) (n : W≠0) : 2 ≤ W.rank := by
  exact two_le W.rank (fun e => n (rank_zero_iff.mp e))
    (fun h => n (recognize a (Ray.perpendicular w l r) (product_of_rank w l r n h)))

theorem pole_rank (a : AlgebraicIndependent ℚ (flat U)) (x : Escaping U) :
    2 ≤ (part (-1) x.val.val).rank := by
  have c := x.val.property
  have k : low 1 (scale (datum U)) := by rw [scale,shrinking_data]; exact mono_low _ _
  have z : part 1 (scale (datum U))=U := by rw [scale,shrinking_data,part_mono]
  have j := (shrinking_dichotomy c k (by norm_num) (by rwa [z])).resolve_left x.property
  have v := first_orth c k j.1
  have w := first_orth (transpose_branch c) k.tr j.1.tr
  rw [z] at v
  rw [part_transpose,z,part_transpose] at w
  exact rank_bound a j.2.2.1 v w j.2.1

end SP03.Series.Small
end
