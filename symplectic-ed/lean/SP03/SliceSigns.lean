module
public import SP03.SliceBezout

/-! The finite ambiguity of a normalized factorization. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Gauge.Slice
open Matrix
variable {m r : ℕ} {R : Type} [CommRing R]
variable {U Z : ComplexMat m} {A B : Thin m r}

abbrev Label (r : ℕ) := Equiv.Perm (Fin r) × (Fin r → Bool)
def sign (b : Bool) : ℂ := if b then 1 else -1
def signed (g : Label r) : Sq r ℂ := of fun i j => if i = g.1 j then sign (g.2 j) else 0

theorem sign_sq (b : Bool) : sign b * sign b = 1 := by cases b <;> norm_num [sign]

theorem signed_orth (g : Label r) : (signed g)ᵀ*signed g=1 := by
  ext i j
  simp [Matrix.mul_apply,signed,Matrix.one_apply,g.1.injective.eq_iff]
  by_cases h : i=j
  · subst j; simp [sign_sq]
  · simp [h,Ne.symm h]

theorem signed_diag (g : Label r) (d : Fin r → ℂ) :
    diagonal d*signed g=signed g*diagonal (d ∘ g.1) := by
  ext i j
  rw [diagonal_mul,mul_diagonal]
  by_cases e : i=g.1 j
  · subst i; simp [mul_comm]
  · simp [signed,e]

theorem signed_inj : Function.Injective (signed (r:=r)) := by
  intro g f w
  have k (i) : (signed g) (g.1 i) i = (signed f) (g.1 i) i :=
    congrArg (fun M => M (g.1 i) i) w
  have h (i) : g.1 i=f.1 i := by
    by_contra b
    have e := k i
    simp [signed,b,sign] at e
    split at e <;> norm_num at e
  refine Prod.ext (Equiv.ext h) (funext fun i => ?_)
  have u : sign (g.2 i) = sign (f.2 i) := by simpa [signed,h i] using k i
  cases e : g.2 i <;> cases d : f.2 i <;> first | rfl | norm_num [sign,e,d] at u

variable {d e : Fin r → ℂ} {P Q : Thin m r}

theorem Normal.change (x : Normal Z A B d) (g : Label r) :
    Normal Z (A*signed g) (B*signed g) (d ∘ g.1) := by
  have a := signed_orth g
  have k : (B*signed g)ᵀ*(B*signed g)=diagonal (d ∘ g.1) := by
    rw [transpose_mul,Matrix.mul_assoc,← Matrix.mul_assoc Bᵀ,x.gram,signed_diag,
      ← Matrix.mul_assoc,a,Matrix.one_mul]
  refine ⟨?_,?_,k,?_,x.sep.comp g.1.injective⟩
  · rw [transpose_mul,Matrix.mul_assoc,← Matrix.mul_assoc (signed g),mul_eq_one_comm.mp a,
      Matrix.one_mul,← x.prod]
  · rw [transpose_mul,Matrix.mul_assoc,← Matrix.mul_assoc Aᵀ,x.norm,Matrix.one_mul,a]
  · have t := x.reg
    rw [isUnit_iff_ne_zero,det_diagonal,Finset.prod_ne_zero_iff] at t ⊢
    exact fun _ _ => t _ (Finset.mem_univ _)

theorem Normal.left (x : Normal Z A B d) : (B*(diagonal d)⁻¹)ᵀ*B=1 := by
  rw [transpose_mul,Matrix.mul_assoc,x.gram,transpose_nonsing_inv,diagonal_transpose,
    nonsing_inv_mul _ x.reg]

theorem Normal.right (x : Normal Z A B d) : Zᵀ*A=B := by
  rw [x.prod,transpose_mul,transpose_transpose,Matrix.mul_assoc,x.norm,Matrix.mul_one]

theorem Normal.transition (x : Normal Z A B d) (y : Normal Z P Q e) :
    A*(Aᵀ*P)=P ∧ B*(Aᵀ*P)=Q ∧ (Aᵀ*P)ᵀ*(Aᵀ*P)=1 ∧
      diagonal d*(Aᵀ*P)=(Aᵀ*P)*diagonal e := by
  have t : A*Aᵀ*Z=Z := by
    rw [x.prod,← Matrix.mul_assoc,Matrix.mul_assoc A,x.norm,Matrix.mul_one]
  have w : Z*(Q*(diagonal e)⁻¹)=P := by
    rw [y.prod,Matrix.mul_assoc,back_pair y.left,Matrix.mul_one]
  have u : A*(Aᵀ*P)=P := by
    rw [← Matrix.mul_assoc,← w,← Matrix.mul_assoc,t]
  have v : B*(Aᵀ*P)=Q := by
    rw [← x.right,Matrix.mul_assoc,u,y.right]
  refine ⟨u,v,?_,?_⟩
  · rw [transpose_mul,transpose_transpose,Matrix.mul_assoc,u,y.norm]
  · have a : Z*Q=P*diagonal e := by rw [y.prod,Matrix.mul_assoc,y.gram]
    calc
      _ = Bᵀ*Q := by rw [← x.gram,Matrix.mul_assoc,v]
      _ = _ := by rw [← x.right,transpose_mul,transpose_transpose,Matrix.mul_assoc,a,
        Matrix.mul_assoc]

theorem monomial {W : Sq r ℂ} (u : Wᵀ*W=1)
    (t : diagonal d * W=W * diagonal e) (i : Function.Injective d) (j : Function.Injective e) :
    ∃ g : Label r, W=signed g ∧ e=d ∘ g.1 := by
  have l (a b) (h : W a b ≠ 0) : d a=e b := by
    apply mul_right_cancel₀ h
    have z : (diagonal d * W) a b=(W * diagonal e) a b := congrArg (fun M => M a b) t
    rwa [diagonal_mul,mul_diagonal,mul_comm (W a b)] at z
  have n (b) : ∑ a, W a b * W a b = 1 := by
    simpa [Matrix.mul_apply] using congrArg (fun M => M b b) u
  have q (b) : ∃ a, W a b ≠ 0 := by
    by_contra! z
    simpa [z] using n b
  choose f v using q
  have m (a b) (h : a ≠ f b) : W a b=0 := by
    by_contra o
    exact h (i ((l a b o).trans (l _ _ (v b)).symm))
  have k (b) : ∃ s, W (f b) b=sign s := by
    have g : W (f b) b ^ 2=1 := by
      have p := n b
      rw [Finset.sum_eq_single (f b) (fun a _ h => by rw [m a b h,zero_mul])
        (fun h => (h (Finset.mem_univ _)).elim)] at p
      rwa [pow_two]
    rcases sq_eq_one_iff.mp g with p|p
    · exact ⟨true,p⟩
    · exact ⟨false,p⟩
  choose s hs using k
  have fi : Function.Injective f := by
    intro a b z
    apply j
    rw [← l _ _ (v a),← l _ _ (v b),z]
  let g : Label r := (Equiv.ofBijective f (Finite.injective_iff_bijective.mp fi),s)
  refine ⟨g,?_,funext fun b => (l _ _ (v b)).symm⟩
  ext a b
  change W a b=if a=f b then sign (s b) else 0
  split
  · subst a; exact hs b
  · exact m _ _ (by assumption)

theorem Normal.unique_up_to (x : Normal Z A B d) (y : Normal Z P Q e) :
    ∃ g : Label r, P=A*signed g ∧ Q=B*signed g ∧ e=d ∘ g.1 := by
  obtain ⟨a,b,u,t⟩ := x.transition y
  obtain ⟨g,l,k⟩ := monomial u t x.sep y.sep
  exact ⟨g,by rw [← l,a],by rw [← l,b],k⟩

end SP03.Series.Gauge.Slice
end
