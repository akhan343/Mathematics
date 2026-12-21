module
public import SP03.FlowPoleSix

/-! Transport of local seed existence from six normalized initial lines.
Every transformation is applied in reverse order to the data. -/
@[expose] public section
noncomputable section
namespace SP03.Series.DiagPhase.FlowPole
open Matrix DiagonalLoss AlgBridge Triple Function
set_option maxHeartbeats 2400000
variable {U : HF} {d : I → ℂ} {q : ℚ} {L : M}

def Hit (U : HF) (q : ℚ) (L : M) :=
  ∃ (X : HF) (c : ℂ), critical U X ∧ low q X ∧ c ≠ 0 ∧ part q X=c • L

theorem Hit.represent (h : Hit U q L) (z : L ≠ 0) :
    ∃ X : HF, critical U X ∧ low q X ∧ part q X ≠ 0 ∧ line (part q X)=line L := by
  obtain ⟨X,c,k,l,b,v⟩ := h
  refine ⟨X,k,l,by rw [v]; exact smul_ne_zero b z,?_⟩
  rw [v]
  exact Eq.symm (Submodule.span_singleton_eq_span_singleton.mpr ⟨Units.mk0 _ b,rfl⟩)

theorem Hit.scale {c : ℂ} (h : Hit U q (c • L)) (b : c ≠ 0) : Hit U q L := by
  obtain ⟨X,a,k,l,v,e⟩ := h
  exact ⟨X,a*c,k,l,mul_ne_zero v b,by rw [e,smul_smul]⟩

theorem Hit.masked (g : Mask) (h : Hit (signsF g U) q L) : Hit U q (signs g L) := by
  obtain ⟨X,c,k,l,b,v⟩ := h
  have t := signsF_critical g k
  rw [signsF_twice] at t
  refine ⟨signsF g X,c,t,signsF_low g l,b,?_⟩
  rw [signsF_part g l,v,signs,signs,Matrix.mul_smul,Matrix.smul_mul]

theorem Hit.reflected (h : Hit (mirror U) q L) : Hit U q (mirror L) := by
  obtain ⟨X,c,k,l,b,v⟩ := h
  have t := DiagPole.mirror_critical k
  rw [mirror_twice] at t
  refine ⟨mirror X,c,t,mirror_low l,b,?_⟩
  rw [mirror_part,v,mirror,mirror,Matrix.mul_smul,Matrix.smul_mul]

theorem Hit.transposed (h : Hit Uᵀ q L) : Hit U q Lᵀ := by
  obtain ⟨X,c,k,l,b,v⟩ := h
  have t := tr_critical k
  rw [transpose_transpose] at t
  exact ⟨Xᵀ,c,t,l.tr,b,by rw [part_transpose,v,transpose_smul]⟩

def side (o : Bool) (U : HF) := if o then Uᵀ else U
def eig (e : Bool) (U : HF) := if e then U else mirror U
def source (g : Mask) (o e : Bool) (U : HF) := signsF g (eig e (side o U))

theorem transfer (d : I → ℂ) (o e t : Bool) (i : Label)
    (h : Hit (source (select t i) o e U) (rateL (rep (index i))) (standard d (index i))) :
    Hit U (rateL i) (lead d (o,e,t,i)) := by
  have s := Hit.masked (U:=eig e (side o U)) (select t i) h
  rw [sign_raw,rep_rate] at s
  have z := s.scale (factor_ne _)
  have v : Hit (side o U) (rateL i) (raw d e t i) := by
    cases e
    · rw [← flip_raw]
      exact z.reflected
    exact z
  cases o
  · exact v
  exact v.transposed

/-- A uniform proof for six representatives must be instantiated at the
transformed inputs, which need not equal the original one. -/
def Six (d : I → ℂ) (U : HF) :=
  ∀ (i : Kind) (g : Mask) (o e : Bool),
    Hit (source g o e U) (rateL (rep i)) (standard d i)

def Moving (U : HF) :=
  ∃ X : Fin 16 → HF, (∀ i, critical U (X i)) ∧
    (∀ i, low (-1) (X i)) ∧ (∀ i, part (-1) (X i) ≠ 0) ∧
    Injective (fun i => line (part (-1) (X i)))

theorem Six.all (h : Six d U) (i : Index) : Hit U (rate (.inl i)) (lead d i) := by
  obtain ⟨o,e,t,i⟩ := i
  exact transfer d o e t i (h _ _ _ _)

theorem six_seeds (a : AlgebraicIndependent ℚ d) (h : Six d U) (w : Moving U) :
    FixedSeeds d U := by
  have z (i : Index) : lead d i ≠ 0 :=
    (turn_direction i.1 (valid a i.2.1 i.2.2.1 i.2.2.2).1).nz
  choose Y c l v k using fun i => (h.all i).represent (z i)
  obtain ⟨Z,b,s,u,j⟩ := w
  refine ⟨Sum.elim Y Z,?_,?_,?_,k,j⟩
  · exact Sum.rec c b
  · exact Sum.rec l s
  exact Sum.rec v u

theorem six_count {f : F ≃+* ℂ} (a : AlgebraicIndependent ℚ d)
    (h : AlgebraicIndependent ℚ (flat (f.mapMatrix U))) (r : rot U = U)
    (v : Six d U) (w : Moving U) : 416 ≤ Nat.card (Esc U) :=
  fixed_count a h r (six_seeds a v w)

end SP03.Series.DiagPhase.FlowPole
end
