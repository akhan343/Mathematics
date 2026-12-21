module
public import SP03.PlaneBalance

/-! Uniform compactness test in every ambient rank and the equivalence to one six-coordinate count. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Gauge.Plane
open Matrix


namespace Pole
variable {m : ℕ} {f : Series.F ≃+* ℂ} {U Z V : Mat m Series.F} {p q : ℚ}

variable {X Y D R : ComplexMat m} {A B E H : Frame m ℂ} {d : Idx m → ℂ}

theorem incompatible (a : AlgebraicIndependent ℚ d) (g : Direction d Y)
    (r : Y.rank=2) (l : Fits (diagonal d) Y) (z : Fits (diagonal d) Yᵀ) : False := by
  obtain ⟨A,B,E,H,p,b,c,o,v⟩ := anchor_frames a g r
  have p' : Yᵀ=B*Aᵀ := by rw [p,transpose_mul,transpose_transpose]
  obtain ⟨K,s,u,h⟩ := finite_left a g r.le l p b c
  obtain ⟨L,t,w,k⟩ := finite_left a g.flip (by rw [rank_transpose,r]) z p' c b
  obtain ⟨x,y⟩ := hollow g p o h
  obtain ⟨j,i⟩ := hollow g.flip p' v k
  have u' : K 1 0=K 0 1 := congrArg (fun M => M 0 1) u
  have w' : L 1 0=L 0 1 := congrArg (fun M => M 0 1) w
  let α := K 0 1*L 0 1
  have q : α+α=(K*L).trace := by
    simp [trace,Matrix.mul_apply,Fin.sum_univ_two,u',w',x,y,j,i,α]
  have f : α*α=(K*L).det := by
    rw [det_mul,det_fin_two,det_fin_two,x,y,j,i,u',w']
    unfold α; ring
  have many := many_rows.mpr (width a g r.le)
  exact (either_sign a p many K L u w q f h k).2.2 rfl

theorem no_escape (a : AlgebraicIndependent ℚ d)
    (h : central (f.mapMatrix U) (f.mapMatrix Z)) (b : over (diagonal d) U)
    (r : (f.mapMatrix Z).rank≤2) : low 0 Z := by
  by_contra e
  obtain ⟨q,t,l,g,w⟩ := obstruction a h b e
  have v := le_antisymm r (g.lower.trans w)
  apply incompatible a g (le_antisymm (w.trans r) g.lower) (fits_initial h v b l)
  have k : central (f.mapMatrix Uᵀ) (f.mapMatrix Zᵀ) := ⟨h.2,h.1⟩
  have u : over (diagonal d) Uᵀ := ⟨b.1.tr,by rw [part_transpose,b.2,diagonal_transpose]⟩
  exact fits_initial k (by change (f.mapMatrix Z)ᵀ.rank=2; rw [rank_transpose,v]) u l.tr

theorem compact_specialization (a : AlgebraicIndependent ℚ d) :
    OftenBounded (diagonal d) := by
  obtain ⟨P,h,s⟩ := line_exists (diagonal d)
  obtain ⟨f⟩ := complex_model
  suffices IntegralFiber f P 2 from h ▸ curve_often s this
  intro z
  have u : f.mapMatrix (f.symm.mapMatrix z.val)=z.val :=
    Matrix.ext fun _ _ => f.apply_symm_apply _
  have k : over (diagonal d) (formal P) := h ▸ over_formal P
  exact no_escape a (f:=f) (by rw [u]; exact z.property.1) k (by rw [u,z.property.2])

theorem one_count {e : Idx 3 → ℂ} (hm : 3 ≤ m) (b : AlgebraicIndependent ℚ e) :
    centreCount m 2=predicted m ↔ Nonempty (FullSupport e ≃ Fin 80) := by
  obtain ⟨d,a⟩ : ∃ d : Idx m → ℂ, AlgebraicIndependent ℚ d := by
    obtain ⟨U,t,_⟩ := witnesses m
    exact ⟨_,t.comp (fun i : Idx m => (i,i)) (fun _ _ h => congrArg Prod.fst h)⟩
  exact (all_rank_criterion a b hm).trans (and_iff_left (compact_specialization a))

theorem quartic_iff (m : ℕ) (hm : 3 ≤ m) :
    centreCount m 2=predicted m ↔ centreCount 3 2=116 := by
  obtain ⟨U,t,_⟩ := witnesses 3
  have a := t.comp (fun i : Idx 3 => (i,i)) (fun _ _ h => congrArg Prod.fst h)
  exact (one_count hm a).trans (triple_criterion a).symm

theorem rank_four_iff : centreCount 4 2=520 ↔ centreCount 3 2=116 :=
  quartic_iff 4 (by decide)

end Pole

end SP03.Series.Gauge.Plane
end

