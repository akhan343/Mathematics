module
public import SP03.MirrorRouteFinite

/-! Quarter turns identify the opposite-sign fixed sectors. -/
@[expose] public section
noncomputable section
namespace SP03.Series.MirrorRoute
open Matrix JointBridge Gauge.Plane.Pole Gauge.Plane.Pole.Cut
open Gauge.Plane.Pole.Cut.Verify.Mirror
open PrimeLift PrimeFiber Compress
set_option maxHeartbeats 1200000
abbrev Mask := Fin 4 → Bool
abbrev Index := Idx 4

def swapAt (s : Mask) : Index → Index :=
  Sum.elim (fun i => if s i then Sum.inr i else Sum.inl i)
    (fun i => if s i then Sum.inl i else Sum.inr i)

theorem double_swap (s : Mask) (i : Index) : swapAt s (swapAt s i)=i := by
  cases i with
  | inl i => cases g : s i <;> simp [swapAt,g]
  | inr i => cases g : s i <;> simp [swapAt,g]

def perm (s : Mask) : Index ≃ Index :=
  ⟨swapAt s,swapAt s,double_swap s,double_swap s⟩

def phase (s : Mask) : Index → ℂ :=
  Sum.elim (fun _ => 1) (fun i => if s i then -1 else 1)

theorem phase2 (s : Mask) (i : Index) : phase s i*phase s i=1 := by
  cases i <;> simp [phase]; split <;> simp

def turn (s : Mask) (X : ComplexMat 4) : ComplexMat 4 :=
  of (fun i j => phase s i * phase s j * X (perm s i) (perm s j))

variable (s : Mask) (X Y : ComplexMat 4)
theorem turn_injective : Function.Injective (turn s) := by
  intro A B h
  ext i j
  obtain ⟨i,rfl⟩ := (perm s).surjective i
  obtain ⟨j,rfl⟩ := (perm s).surjective j
  have n (i) : phase s i ≠ 0 := fun e =>
    zero_ne_one (by simpa only [e,zero_mul] using phase2 s i)
  exact mul_left_cancel₀ (mul_ne_zero (n i) (n j)) (congrArg (fun M => M i j) h)

theorem turn_tr : turn s Xᵀ = (turn s X)ᵀ := by
  ext i j
  simp [turn,mul_comm (phase s i) (phase s j)]

theorem turn_mul : turn s (X*Y) = turn s X * turn s Y := by
  ext i j
  simp only [turn,of_apply,Matrix.mul_apply,Finset.mul_sum]
  rw [← Equiv.sum_comp (perm s) (fun k => phase s i * phase s j *
      (X (perm s i) k * Y k (perm s j)))]
  apply Finset.sum_congr rfl
  intro k _
  linear_combination -(phase s i * phase s j * X (perm s i) (perm s k) *
    Y (perm s k) (perm s j)) * phase2 s k

theorem turn_sub : turn s (X-Y) = turn s X - turn s Y := by
  ext i j; simp [turn,mul_sub]

theorem turn_add : turn s (X+Y) = turn s X + turn s Y := by
  ext i j; simp [turn,mul_add]

theorem turn_zero : turn s 0 = 0 := by ext i j; simp [turn]

theorem turn_std : turn s (std 4 ℂ) = std 4 ℂ := by
  ext i j
  rcases i with i|i <;> rcases j with j|j <;>
    by_cases h : i=j <;> cases a : s i <;> cases b : s j <;>
    simp_all [turn,std_blocks,phase,perm,swapAt]

theorem turn_diag (d : Index → ℂ) :
    turn s (diagonal d)=diagonal (d ∘ perm s) := by
  ext i j
  by_cases h : i=j
  · subst j; simp [turn,phase2]
  simp [turn,h,diagonal_apply]

def Opposite (s : Mask) (X : ComplexMat 4) :=
  ∀ i j, (perm s i).isLeft ≠ (perm s j).isLeft → X i j = 0

theorem turned (k : Opposite s X) : Sector (turn s X) := by
  intro i j h
  have q : X (perm s i) (perm s j) = 0 :=
    k _ _ (by change (swapAt s (swapAt s i)).isLeft ≠ (swapAt s (swapAt s j)).isLeft
              rwa [double_swap,double_swap])
  simp [turn,q]

theorem turn_critical {U X : ComplexMat 4} (c : critical U X) :
    critical (turn s U) (turn s X) := by
  rw [polynomial_system,Sp,skew,residual] at c ⊢
  refine ⟨?_,?_⟩
  · simpa only [turn_mul,turn_tr,turn_std] using congrArg (turn s) c.1
  have n (Z : ComplexMat 4) : turn s (-Z) = - turn s Z := by ext i j; simp [turn]
  simpa only [turn_mul,turn_tr,turn_std,turn_sub,n] using congrArg (turn s) c.2


theorem turn_quadratic (X : ComplexMat 4) :
    turn s (quadratic X) = quadratic (turn s X) := by
  change turn s (Xᵀ*std 4 ℂ*X - (Xᵀ*X*std 4 ℂ+(Xᵀ*X*std 4 ℂ)ᵀ)) =
    (turn s X)ᵀ *std 4 ℂ*turn s X -
    ((turn s X)ᵀ *turn s X*std 4 ℂ+((turn s X)ᵀ *turn s X*std 4 ℂ)ᵀ)
  simp only [turn_sub,turn_add,turn_mul,turn_tr,turn_std]

theorem turn_linear (X U : ComplexMat 4) :
    turn s (Cut.linear U X) = Cut.linear (turn s U) (turn s X) := by
  have a : turn s (J₀ 4 ℂ) = J₀ 4 ℂ := turn_std s
  simp only [Cut.linear,turn_sub,turn_mul,turn_tr,a]

variable {d : Index → ℂ} {W : ComplexMat 4}

theorem no_opposite_direction (a : AlgebraicIndependent ℚ d)
    (z : Cone diagonalSet (diagonal d) W) (t : Opposite s W) : W=0 := by
  apply turn_injective s
  rw [turn_zero]
  refine no_mirror_direction (a.comp _ (perm s).injective) ?_ (turned s W t)
  constructor
  · rw [← turn_quadratic,z.square,turn_zero]
  · rw [← turn_tr,← turn_quadratic,z.dual,turn_zero]
  · change Cut.linear (diagonal (d ∘ perm s)) (turn s W)=0
    rw [← turn_diag,← turn_linear,z.right,turn_zero]
  · change Cut.linear (diagonal (d ∘ perm s))ᵀ (turn s W)ᵀ=0
    rw [← turn_diag,← turn_tr,← turn_tr,← turn_linear,z.left,turn_zero]
  · intro i j hij
    change i=j at hij
    subst j
    have h : W (perm s i) (perm s i)=0 := z.marked _ _ rfl
    simp [turn,h]

theorem mirror_of_sector {X : ComplexMat 4} (t : Sector X) : Triple.mirror X=X := by
  ext i j
  rcases i with i|i <;> rcases j with j|j <;> simp [Triple.mirror,Triple.parity]
  · rw [t (.inl i) (.inr j) (by simp),neg_zero]
  · rw [t (.inr i) (.inl j) (by simp),neg_zero]

abbrev OppositeFiber (s : Mask) (d : Index → ℂ) :=
  {X // critical (diagonal d) X ∧ Opposite s X}

theorem opposite_finite (a : AlgebraicIndependent ℚ d) : Finite (OppositeFiber s d) := by
  let e : OppositeFiber s d → MirrorFiber (d ∘ perm s) := fun X =>
    ⟨turn s X.val,by rw [← turn_diag]; exact turn_critical s X.property.1,
      mirror_of_sector (turned s _ X.property.2)⟩
  let := mirror_finite (a.comp _ (perm s).injective)
  exact Finite.of_injective e fun _ _ h => Subtype.ext (turn_injective s (congrArg Subtype.val h))

theorem opposite_card (a : AlgebraicIndependent ℚ d) :
    Nat.card (OppositeFiber s d)=Nat.card (MirrorFiber d) := by
  let p := perm s
  let := mirror_finite a
  let := opposite_finite s a
  let := mirror_finite (a.comp _ p.injective)
  have eq : Nat.card (MirrorFiber (d ∘ p)) = Nat.card (MirrorFiber d) := by
    obtain ⟨f,w⟩ := Series.conjugate (a.comp _ p.injective) a
    have k : f.mapMatrix (diagonal (d ∘ p))=diagonal d := by
      ext i j
      change f (diagonal _ i j)=_
      by_cases z : i=j
      · subst j; rw [diagonal_apply_eq,diagonal_apply_eq,w]
      · rw [diagonal_apply_ne _ z,diagonal_apply_ne _ z,map_zero]
    let g : ComplexMat 4 ≃ ComplexMat 4 :=
      ⟨f.mapMatrix, f.symm.mapMatrix,fun _ => Matrix.ext fun _ _ => f.symm_apply_apply _,
        fun _ => Matrix.ext fun _ _ => f.apply_symm_apply _⟩
    apply Nat.card_congr
    apply g.subtypeEquiv
    intro X
    change critical (diagonal (d ∘ p)) X ∧ Triple.mirror X=X ↔
      critical (diagonal d) (f.mapMatrix X) ∧ Triple.mirror (f.mapMatrix X)=f.mapMatrix X
    rw [Series.transport f,k]
    refine and_congr_right fun _ => ?_
    change Triple.mirror X=X ↔ Triple.mirror (f.toRingHom.mapMatrix X)=f.toRingHom.mapMatrix X
    rw [← Triple.mirror_map]
    exact ⟨congrArg _,fun h => Matrix.map_injective f.injective h⟩
  rw [← eq]
  apply le_antisymm
  · let e : OppositeFiber s d → MirrorFiber (d ∘ p) := fun X =>
      ⟨turn s X.val,by unfold p; rw [← turn_diag]; exact turn_critical s X.property.1,
        mirror_of_sector (turned s _ X.property.2)⟩
    exact Nat.card_le_card_of_injective e fun _ _ h =>
      Subtype.ext (turn_injective s (congrArg Subtype.val h))
  · have e : turn s (diagonal (d ∘ p)) = diagonal d := by
      rw [turn_diag]
      exact congrArg diagonal (funext fun i => congrArg d (double_swap s i))
    let g : MirrorFiber (d ∘ p) → OppositeFiber s d := fun X =>
      ⟨turn s X.val,by rw [← e]; exact turn_critical s X.property.1,by
        intro i j h
        have z := sector_of_mirror X.property.2 _ _ h
        simp [turn,z]⟩
    exact Nat.card_le_card_of_injective g fun _ _ h =>
      Subtype.ext (turn_injective s (congrArg Subtype.val h))

variable {U X : Mat 4 F}

/-- Any pole at this datum must break every opposite sign symmetry in its leading coefficient. -/
theorem opposite_leading (a : AlgebraicIndependent ℚ d) (c : critical U X)
    (b : over (diagonal d) U) {q : ℚ} (k : q<0) (l : low q X)
    (t : Opposite s (part q X)) : part q X=0 := by
  obtain ⟨f⟩ := complex_model
  have y := (Series.transport f _ _).mp c
  have u := transpose_branch c
  have r := orth_critical c b.1 l
  have w := orth_critical u b.1.tr l.tr
  rw [b.2] at r
  rw [part_transpose,part_transpose,b.2] at w
  have i : central 0 (part q X) := by
    refine ⟨infinity_critical c b.1 l k,?_⟩
    rw [transpose_zero,← part_transpose]
    exact infinity_critical u b.1.tr l.tr k
  have off (i j) (v : (i,j)∈diagonalSet) : part q X i j=0 := by
    obtain ⟨δ,z⟩ := (diagonal_sample a).diff v
    have o := critical_perpendicular y l k.ne b.1 δ
    rwa [b.2,z,pairing,trace_mul_comm,trace_single_mul,one_smul,transpose_apply] at o
  exact no_opposite_direction s a (from_direction i r w off) t


/-- It is enough to know integrality on the cross entries for any one opposite sign. -/
theorem opposite_bounded (a : AlgebraicIndependent ℚ d) (c : critical U X)
    (b : over (diagonal d) U)
    (t : ∀ i j, (perm s i).isLeft ≠ (perm s j).isLeft → ∀ q < 0, (X i j).coeff q = 0) :
    low 0 X := by
  by_contra e
  have z : X≠0 := by rintro rfl; exact e (fun _ _ _ _ => rfl)
  obtain ⟨q,l,n⟩ := leading z
  have k : q<0 := lt_of_not_ge fun u => e (l.mono u)
  exact n (opposite_leading s a c b k l (fun i j h => t i j h q k))

#print axioms no_opposite_direction
#print axioms opposite_leading
#print axioms opposite_bounded
#print axioms opposite_finite
#print axioms opposite_card

end SP03.Series.MirrorRoute
