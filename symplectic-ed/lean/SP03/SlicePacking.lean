module
public import SP03.SliceSigns

/-! Reconstruct the central point and recover the unique multiplier coordinates. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Gauge.Slice
open Matrix
variable {m r : ℕ} {R : Type} [CommRing R]
variable {U Z : ComplexMat m} {A B : Thin m r}

variable {d : Fin r → ℂ} {S T : Sq r ℂ}

def pack (d : Fin r → ℂ) (S T : Sq r ℂ) (i : Param r) : ℂ :=
  if i.1 < i.2 then S i.1 i.2 else if i.2 < i.1 then T i.2 i.1 else d i.1

theorem pack_alt (s : Sᵀ = -S) (t : Tᵀ = -T) (b : Bool) :
    alt (pack d S T) b = if b then T else S := by
  have a {L : Sq r ℂ} (l : Lᵀ = -L) (i j) : L j i = -L i j :=
    congrArg (fun M => M i j) l
  have u {L : Sq r ℂ} (l : Lᵀ = -L) (i) : L i i=0 :=
    twice (a:=(2:ℂ)⁻¹) (by norm_num) (a l i i)
  ext i j
  rcases lt_trichotomy i j with h|h|h
  · cases b <;> simp [alt,pack,h,h.not_gt]
  · subst j; cases b <;> simp [alt,pack,u s,u t]
  · cases b <;> simp [alt,pack,h,h.not_gt,a s i j,a t i j]

theorem pack_inv (p : Param r → ℂ) :
    pack (diagP p) (alt p false) (alt p true) = p := by
  funext ⟨i,j⟩
  rcases lt_trichotomy i j with h|h|h
  · simp [pack,alt,h]
  · subst j; simp [pack,diagP]
  · simp [pack,alt,h,h.not_gt]

theorem Normal.rank (x : Normal Z A B d) : Z.rank=r := by
  apply le_antisymm
  · rw [x.prod]
    exact (rank_mul_le_left _ _).trans (by simpa using rank_le_card_width A)
  · have t := (rank_mul_le_left (Aᵀ*Z) B).trans (rank_mul_le_right _ _)
    rwa [x.prod,← Matrix.mul_assoc,x.norm,Matrix.one_mul,x.gram,
      rank_of_det_ne_zero (isUnit_iff_ne_zero.mp x.reg),Fintype.card_fin,← x.prod] at t

def encoded (U Z : ComplexMat m) (A B : Thin m r) (d : Fin r → ℂ) : Full m r → ℂ :=
  Sum.elim (pack d (mult A ((U-Z)*B)) (mult (B*(diagonal d)⁻¹) ((U-Z)ᵀ*A))) (join A B)

theorem Normal.good (x : Normal Z A B d) (c : central U Z) : Good U (encoded U Z A B d) := by
  have n := incident_iff.mp c
  have a : skew ((U-Z)*B*Aᵀ*std m ℂ) := by
    simpa only [x.prod,transpose_mul,transpose_transpose,Matrix.mul_assoc] using n.2.2
  have b : skew ((U-Z)ᵀ*A*Bᵀ*std m ℂ) := by
    simpa only [x.prod,Matrix.mul_assoc] using n.1.2
  obtain ⟨s,y⟩ := recover x.norm a
  obtain ⟨t,w⟩ := recover x.left b
  let S := mult A ((U-Z)*B)
  let T := mult (B*(diagonal d)⁻¹) ((U-Z)ᵀ*A)
  have e : diagP (pack d S T)=d := by funext i; simp [diagP,pack]
  change Solution (std m ℂ) U A B (alt (pack d S T) false) (alt (pack d S T) true)
    (diagP (pack d S T))
  rw [e,pack_alt s t,pack_alt s t]
  refine ⟨x.norm,x.gram,x.reg,separate x.sep,
    (frame_of_factor ⟨_,x.norm⟩ x.left ?_).1,
    (frame_of_factor ⟨_,x.left⟩ x.norm ?_).1,s,t,by rwa [← x.prod],by rwa [← x.prod]⟩
  · rw [← x.prod]
    exact c.1.1
  · simpa only [x.prod,transpose_mul,transpose_transpose] using c.2.1

def matrix (v : Full m r → ℂ) := fstM (vec v)*(sndM (vec v))ᵀ

theorem Normal.matrix (x : Normal Z A B d) (U : ComplexMat m) :
    Slice.matrix (encoded U Z A B d)=Z := x.prod.symm

variable {x : Full m r → ℂ}
theorem Good.normal (g : Good U x) :
    Normal (matrix x) (fstM (vec x)) (sndM (vec x)) (diagP (par x)) := by
  refine ⟨rfl,g.norm,g.gram,g.reg,?_⟩
  intro i j e
  by_contra t
  exact isUnit_iff_ne_zero.mp (g.sep i j t) (sub_eq_zero.mpr e)

theorem Good.central (g : Good U x) : Series.central U (matrix x) :=
  central_of rfl g.isoA g.isoB g.skewS g.skewT g.first g.second

theorem Good.repack (g : Good U x) :
    encoded U (matrix x) (fstM (vec x)) (sndM (vec x)) (diagP (par x))=x := by
  unfold encoded matrix
  rw [g.first,g.second,extract g.norm,extract g.left,pack_inv,Gauge.split]
  funext i
  cases i <;> rfl

end SP03.Series.Gauge.Slice
end
