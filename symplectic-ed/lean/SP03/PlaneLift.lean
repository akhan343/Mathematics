module
public import SP03.PlaneLinear

/-! Hensel lifting of the frame equations over the completed algebraic closure. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Gauge.Plane
open Matrix


open PrimeFiber Filter Topology
variable {m p : ℕ} [Fact p.Prime]
variable {E : Frame m (O p)} {U : Mat m (O p)} {x : State m (O p)}

theorem common {v : State m (O p)} (r : red p ∘ v=0) :
    ∃ a : O p, red p a=0 ∧ ∃ w, v=a • w := by
  by_cases e : v=0
  · exact ⟨0,map_zero _,0,by rw [e,zero_smul]⟩
  obtain ⟨j,t⟩ := Function.ne_iff.mp e
  obtain ⟨i,_,l⟩ := Finset.exists_max_image Finset.univ (fun k => ‖inc p (v k)‖)
    ⟨j, Finset.mem_univ j⟩
  have pos : 0< ‖inc p (v i)‖ := lt_of_lt_of_le
    (norm_pos_iff.mpr (show inc p (v j)≠0 from fun e =>
      t (Subtype.ext e))) (l j (Finset.mem_univ _))
  let w (k) : O p := ⟨inc p (v k)/inc p (v i),(mem_iff _).mpr
    (by rw [norm_div]; exact div_le_one_of_le₀ (l k (Finset.mem_univ k)) pos.le)⟩
  exact ⟨v i,congrFun r i,w,funext fun k => Subtype.ext
    (mul_div_cancel₀ _ (norm_pos_iff.mp pos)).symm⟩

theorem solve (j : (jac (E.map (red p)) (U.map (red p)) (red p ∘ x)).det ≠ 0)
    (q : State m (O p)) : ∃ y, slope E U x y=q := by
  rw [← jac_map,← RingHom.map_det,IsLocalRing.residue_ne_zero_iff_isUnit,jac_det,
    ← LinearMap.isUnit_iff_isUnit_det] at j
  obtain ⟨g,h⟩ := isUnit_iff_exists_inv.mp j
  exact ⟨g q,congrArg (fun f : Module.End (O p) (State m (O p)) => f q) h⟩

def Approx (E : Frame m (O p)) (U : Mat m (O p)) (x : State m (O p)) (t : O p)
    (n : ℕ) (y : State m (O p)) : Prop :=
  red p ∘ y=red p ∘ x ∧ ∃ q, eq E U y=t^(n+1) • q

theorem tower (s : Simple (E.map (red p)) (U.map (red p)) (red p ∘ x)) :
    ∃ (t : O p) (z : ℕ → State m (O p)), red p t=0 ∧ z 0=x ∧
      (∀ n, Approx E U x t n (z n)) ∧ ∀ n, ∃ h, z (n+1)=z n+t^(n+1) • h := by
  obtain ⟨t,a,q,b⟩ := common (v:=eq E U x) (by rw [eq_map,s.1])
  let D n := {y // Approx E U x t n y}
  have step (n : ℕ) (y : D n) : ∃ v : D (n+1), ∃ h, v.val=y.val+t^(n+1) • h := by
    obtain ⟨r,w,g⟩ := y.property
    obtain ⟨h,f⟩ := solve (x:=y.val) (E:=E) (U:=U) (by rw [r]; exact s.2) (-w)
    refine ⟨⟨y.val+t^(n+1) • h,?_,?_⟩,h,rfl⟩
    · funext i
      simp only [Function.comp_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,map_add,
        map_mul,map_pow,a,zero_pow (Nat.succ_ne_zero n),zero_mul,add_zero]
      exact congrFun r i
    · refine ⟨t^n • sqPart h, ?_⟩
      rw [expansion,g,f,smul_neg,add_neg_cancel,zero_add,smul_smul,← pow_add,← pow_mul]
      congr 2
      omega
  choose next h using step
  let w : ∀ n, D n := Nat.rec ⟨x,rfl,q,by simpa using b⟩ next
  exact ⟨t,fun n => (w n).val,a,rfl,fun n => (w n).property,fun n => h n (w n)⟩

theorem continuous_eq (A : Frame m ℂ_[p]) (V : Mat m ℂ_[p]) (i : Pos m) :
    Continuous (fun x => eq A V x i) := by
  rcases i with (i|i)|(⟨j,l⟩|⟨j,l⟩)
  · fin_cases i <;> simp [eq,put,bal,take3,left,sndB,sndM,Matrix.mul_apply] <;> fun_prop
  · fin_cases i <;> simp [eq,put,bal,take3,right,fstA,fstM,Matrix.mul_apply] <;> fun_prop
  all_goals
    fin_cases l <;> simp [eq,put,join,line,part,symm,anti,left,right,fstA,fstM,sndB,sndM,
      Matrix.mul_apply, Fin.sum_univ_two] <;> fun_prop

theorem hensel {v : State m (k p)} (s : Simple (E.map (red p)) (U.map (red p)) v) :
    ∃ y : State m (O p), red p ∘ y=v ∧ Simple E U y := by
  choose b t using fun i => IsLocalRing.residue_surjective (v i)
  have g : red p ∘ b=v := funext t
  obtain ⟨w,z,r,a,h,bz⟩ := tower (x:=b) (E:=E) (U:=U) (by rwa [g])
  have l (i) (n : ℕ) : ∃ f, z (n+1) i=z n i+w^(n+1)*f := by
    obtain ⟨f,e⟩ := bz n
    exact ⟨f i,by rw [e]; rfl⟩
  choose y lim res using fun i => limit_entry r (fun n => z n i) (l i)
  have e : red p ∘ y=v := by
    rw [← g,← a]
    exact funext res
  have conv : Tendsto (fun n => inc p ∘ z n) atTop (𝓝 (inc p ∘ y)) := tendsto_pi_nhds.mpr lim
  refine ⟨y,e,funext fun i => ?_,?_⟩
  · have u := ((continuous_eq (E.map (inc p)) (U.map (inc p)) i).tendsto _).comp conv
    change Tendsto (fun n => eq (E.map (inc p)) (U.map (inc p)) (inc p ∘ z n) i)
      atTop (𝓝 (eq (E.map (inc p)) (U.map (inc p)) (inc p ∘ y) i)) at u
    simp only [← eq_map,Function.comp_apply] at u
    have q := vanish r (fun n => eq E U (z n) i) (fun n => by
      obtain ⟨D,f⟩ := (h n).2
      exact ⟨D i,by rw [f]; rfl⟩)
    exact (show Function.Injective (inc p) from Subtype.val_injective)
      ((tendsto_nhds_unique u q).trans (map_zero _).symm)
  · intro ne
    apply s.2
    rw [← e,← jac_map,← RingHom.map_det,ne,map_zero]

end SP03.Series.Gauge.Plane
end

