module
public import SP03.FiberDegree

/-! A coordinate subspace test for integrality of all ED branches. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Gauge.Plane
open Matrix


namespace Pole
variable {m : ℕ} {f : Series.F ≃+* ℂ} {U Z V : Mat m Series.F} {p q : ℚ}

variable {D Y : ComplexMat m} {S : Set (Entry m)} {d : Idx m → ℂ}


structure Sample (S : Set (Entry m)) (D : ComplexMat m) : Prop where
  off : ∀ i j, (i,j)∉S → D i j=0
  independent : AlgebraicIndependent ℚ (fun a : S => flat D a.val)

def ClearAt (S : Set (Entry m)) (D : ComplexMat m) :=
  ∀ Y, central 0 Y → Orth D Y → Orth Dᵀ Yᵀ → (∀ i j, (i,j)∈S → Y i j=0) → Y=0

theorem Sample.diff (a : Sample S D) {i j} (e : (i,j)∈S) :
    ∃ δ : Derivation ℚ ℂ ℂ, md δ D=Matrix.single i j 1 := by
  obtain ⟨δ,w⟩ := independent_free a.independent
    (fun x => if x.val.1=i ∧ x.val.2=j then 1 else 0)
  refine ⟨δ,?_⟩
  ext u v
  by_cases b : (u,v)∈S
  · rw [Matrix.single_apply]
    simpa only [md,flat,Matrix.map_apply,eq_comm (a:=i),eq_comm (a:=j)] using w ⟨(u,v),b⟩
  have n : ¬(i=u ∧ j=v) := by rintro ⟨rfl,rfl⟩; contradiction
  simp [md,a.off _ _ b,n]

theorem sample_integral (a : Sample S D) (s : ClearAt S D) : EdIntegral D := by
  intro U Z h b
  by_contra e
  obtain ⟨f⟩ := complex_model
  have c' := (Series.transport f _ _).mp h
  have v : Z≠0 := by rintro rfl; exact e (fun _ _ _ _ => rfl)
  obtain ⟨q,l,n⟩ := leading v
  have k : q<0 := lt_of_not_ge fun u => e (l.mono u)
  have c := transpose_branch h
  have t := orth_critical h b.1 l
  have r := orth_critical c b.1.tr l.tr
  rw [b.2] at t
  rw [part_transpose,part_transpose,b.2] at r
  apply n
  apply s _ _ t r
  · intro i j u
    obtain ⟨δ,w⟩ := a.diff u
    have z := critical_perpendicular c' l k.ne b.1 δ
    rwa [b.2,w,pairing,trace_mul_comm,trace_single_mul,one_smul,transpose_apply] at z
  refine ⟨infinity_critical h b.1 l k,?_⟩
  rw [transpose_zero,← part_transpose]
  exact infinity_critical c b.1.tr l.tr k

theorem orth_map {K L : Type} [Field K] [Field L] (φ : K →+* L) (A B : Mat m K) :
    Orth (φ.mapMatrix A) (φ.mapMatrix B) ↔ Orth A B := by
  have j : φ.mapMatrix (std m K)=std m L := by
    rw [std,std,map_neg,RingHom.mapMatrix_apply,Matrix.map_J]
  have tr (X : Mat m K) : φ.mapMatrix Xᵀ=(φ.mapMatrix X)ᵀ := rfl
  have inj : Function.Injective (φ.mapMatrix (m:=Idx m)) := Matrix.map_injective φ.injective
  unfold Orth Balance
  conv_rhs => rw [← inj.eq_iff]
  simp only [map_mul,map_sub,tr,j]

theorem orth_initial (h : Orth U Z) (b : low 0 U) (l : low q Z) :
    Orth (Series.part 0 U) (Series.part q Z) := by
  have k := lead_bal h ((b.tr.left l).sub (l.tr.right b))
  rwa [part_sub,left_part b.tr l,right_part l.tr b,part_transpose,part_transpose] at k

end Pole

end SP03.Series.Gauge.Plane
end

