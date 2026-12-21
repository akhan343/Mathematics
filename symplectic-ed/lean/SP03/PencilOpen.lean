module
public import SP03.Pencil

/-! Local openness of the simultaneous congruence equations. Symmetric
slack variables allow the use of full matrix coordinates throughout. -/
@[expose] public section
noncomputable section
namespace SP03.Pencil
open Matrix Filter Topology
variable {m : ℕ}

abbrev Aux (m : ℕ) := Coords m × Coords m × Coords m × (Fin m → ℂ)
abbrev Out (m : ℕ) := Coords m × Coords m

def start (d : Fin m → ℂ) : Aux m := (flat 1,0,0,d)

def equations (u : Coords m) (x : Aux m) : Out m :=
  let R := matrixOf x.1
  let Q := matrixOf u * R
  (flat (constraint R + symPart (matrixOf x.2.1)),
   flat (gram Q - jd x.2.2.2 + symPart (matrixOf x.2.2.1)))

def family (p : Coords m × Aux m) := (p.1, equations p.1 p.2)

theorem smooth (m : ℕ) : ContDiff ℂ 1 (family (m:=m)) := by
  refine contDiff_fst.prodMk (ContDiff.prodMk ?_ ?_) <;>
    apply contDiff_pi.mpr <;> intro i
  · simp only [constraint,symPart,flat,matrixOf,Matrix.mul_apply,Matrix.add_apply,
      Matrix.sub_apply,Matrix.transpose_apply,Matrix.of_apply]
    fun_prop
  · simp only [jd,paired_diag,symPart,flat,Matrix.add_apply,Matrix.sub_apply,Matrix.mul_diagonal]
    simp only [gram,matrixOf,Matrix.mul_apply,Matrix.transpose_apply,Matrix.of_apply]
    fun_prop

theorem aux_deriv (U R H P : ComplexMat m) (d e : Fin m → ℂ) :
    HasDerivAt (fun t : ℂ => flat (gram (U*(R+t • H)) - jd (d+t • e) + symPart (t • P)))
      (flat (altPart (U*R) (U*H) - jd e + symPart P)) 0 := by
  have eq (t : ℂ) : gram (U*(R+t • H)) - jd (d+t • e) + symPart (t • P) =
      gram (U*R) - jd d + t • (altPart (U*R) (U*H) - jd e + symPart P) + t^2 • gram (U*H) := by
    simp only [gram,altPart,symPart,jd_add,transpose_add,transpose_smul,Matrix.add_mul,
      Matrix.mul_add,Matrix.mul_smul,Matrix.smul_mul,smul_add,smul_sub,smul_smul,pow_two]
    abel
  simp only [eq,flat_add,flat_smul]
  simpa only [Nat.reduceSub,pow_one,mul_zero,zero_smul,add_zero] using!
    (line_deriv (flat (gram (U*R)-jd d)) (flat (altPart (U*R) (U*H) - jd e + symPart P))).add
      ((hasDerivAt_pow 2 (0:ℂ)).smul_const (flat (gram (U*H))))

theorem regular {d : Fin m → ℂ} (inj : Function.Injective d) (y : Out m) :
    ∃ z : Aux m, HasDerivAt (fun t : ℂ =>
      equations (flat (refMat d)) (start d + t • z)) y 0 := by
  obtain ⟨H,P,Q,e,a,b⟩ := simultaneous inj (matrixOf y.1) (matrixOf y.2)
  refine ⟨(flat H,flat P,flat Q,e),?_⟩
  have a' := aux_deriv (1 : ComplexMat m) 1 H P (fun _ => 1) 0
  have b' := aux_deriv (refMat d) 1 H Q d e
  have j' : jd (fun _ : Fin m => 1) = std m ℂ := by simp [jd,paired,halves]
  have j : jd (0 : Fin m → ℂ) = 0 := by simp [jd,paired,halves]
  simp only [one_mul,smul_zero,add_zero,j,j',sub_zero,a,flat_matrix] at a'
  simp only [mul_one,b,flat_matrix] at b'
  have t := a'.prodMk b'
  simp only [equations,start,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
    zero_add,matrix_flat]
  exact t
theorem surjective {d : Fin m → ℂ} (inj : Function.Injective d)
    {L : (Coords m × Aux m) →L[ℂ] (Coords m × Out m)}
    (h : HasFDerivAt family L (flat (refMat d), start d)) :
    L.toLinearMap.range = ⊤ := by
  let u := flat (refMat d)
  let x := start d
  apply LinearMap.range_eq_top.mpr
  rintro ⟨s,w⟩
  have e : (L (s,0)).1 = s := by
    let c := fun t : ℂ => (u + t • s,x)
    have hl : HasFDerivAt family L (c 0) := by simpa [c] using h
    have hf : HasDerivAt (fun t : ℂ => u + t • s) (L (s,0)).1 0 :=
      (hl.comp_hasDerivAt (0 : ℂ) ((line_deriv u s).prodMk (hasDerivAt_const _ x))).fst
    exact hf.unique (line_deriv u s)
  obtain ⟨z,hz⟩ := regular inj (w - (L (s,0)).2)
  have e' : L (0,z) = (0,w - (L (s,0)).2) := by
    let c := fun t : ℂ => (u,x + t • z)
    have hl : HasFDerivAt family L (c 0) := by simpa [c] using h
    exact (hl.comp_hasDerivAt (0 : ℂ)
      ((hasDerivAt_const _ u).prodMk (line_deriv x z))).unique ((hasDerivAt_const _ u).prodMk hz)
  refine ⟨(s,0) + (0,z), ?_⟩
  change L _ = _
  rw [map_add,e']
  exact Prod.ext (by simp [e]) (by simp)

def good (d : Fin m → ℂ) := Function.Injective d ∧ ∀ i, d i ≠ 0

theorem good_near {d : Fin m → ℂ} (h : good d) : ∀ᶠ v in 𝓝 d, good v := by
  have ne : ∀ᶠ v in 𝓝 d, ∀ i, v i ≠ 0 := eventually_all.mpr fun i =>
    ((continuous_apply i).tendsto d).eventually (isOpen_ne.eventually_mem (h.2 i))
  have inj : ∀ᶠ v in 𝓝 d, ∀ i j, i ≠ j → v i ≠ v j := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases e : i = j
    · exact Eventually.of_forall fun _ g => (g e).elim
    have n : ∀ᶠ v in 𝓝 d, v i ≠ v j :=
      (isOpen_ne_fun (continuous_apply i) (continuous_apply j)).mem_nhds (h.1.ne e)
    exact n.mono fun _ t _ => t
  exact (inj.and ne).mono fun _ ⟨i,n⟩ => ⟨fun _ _ eq => by_contra fun e => i _ _ e eq,n⟩

theorem solve_near {d : Fin m → ℂ} (h : good d) :
    ∀ᶠ u in 𝓝 (flat (refMat d)), ∃ x : Aux m, good x.2.2.2 ∧ equations u x = 0 := by
  let w := (flat (refMat d),start d)
  have zero : family w = (w.1,0) := by
    have z : matrixOf (0 : Coords m) = 0 := rfl
    simp [w,family,equations,start,constraint,symPart,z,gram_ref,show flat (0 : ComplexMat m) = 0 from rfl]
  have t : Continuous (fun p : Coords m × Aux m => p.2.2.2.2) := by fun_prop
  have nb : {p : Coords m × Aux m | good p.2.2.2.2} ∈ 𝓝 w := (t.tendsto w).eventually (good_near h)
  have s := (smooth m).hasStrictFDerivAt (x:=w) one_ne_zero
  have hit := image_mem_map (m:=family) nb
  rw [s.map_nhds_eq_of_surj (surjective h.1 s.hasFDerivAt),zero] at hit
  have a : Continuous (fun u : Coords m => (u,(0:Out m))) := continuous_id.prodMk continuous_const
  filter_upwards [(a.tendsto w.1).eventually_mem hit] with u hu
  obtain ⟨⟨v,x⟩,hx,e⟩ := hu
  obtain ⟨rfl,eq⟩ := Prod.mk.inj (show (v,equations v x) = (u,0) from e)
  exact ⟨x,hx,eq⟩

end SP03.Pencil
end
