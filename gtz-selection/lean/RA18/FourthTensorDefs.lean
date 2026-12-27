module
public import RA18.FourthDefs
@[expose] public section
/-! Explicit coordinates for the three-column tensor identities. -/
open Matrix Finset
noncomputable section
namespace RA18.Fourth

def U (C : Mat) := flat ((dev C)^2 - (usq C / 3) • (1 : Mat))
def G (C : Mat) := mean C • bvec C + (2 : ℝ) • U C

def jordan (v : Vec) : Op :=
  Matrix.of fun p q =>
    (if p.1 = q.1 then v (p.2,q.2) / 2 else 0) +
    (if p.2 = q.2 then v (p.1,q.1) / 2 else 0) -
    (if p.1 = p.2 then v q / 3 else 0) -
    (if q.1 = q.2 then v p / 3 else 0)

def CForm (a b c d e f : ℝ) : Mat := !![a,d,e; d,b,f; e,f,c]

def ixnum (p : Ix) : Fin 6 := ![![0,3,4], ![3,1,5], ![4,5,2]] p.1 p.2

def XForm (a b c d e f g h i : ℝ) : Op :=
  let M : Matrix (Fin 6) (Fin 6) ℝ :=
    !![3-a-b,a,b,d,e,-h-i;
       a,3-a-c,c,f,-e-g,h;
       b,c,3-b-c,-d-f,g,i;
       d,f,-d-f,a,-h-i,-e-g;
       e,-e-g,g,-h-i,b,-d-f;
       -h-i,h,i,-e-g,-d-f,c]
  M.submatrix ixnum ixnum

def Normal (X : Op) : Prop := ∃ a b c d e f g h i, X = XForm a b c d e f g h i

theorem Normal.exists_form {X} (h : Normal X) : ∃ a b c d e f g h i, X = XForm a b c d e f g h i := h

theorem exists_cform {C : Mat} (h : C.IsSymm) : ∃ a b c d e f, C = CForm a b c d e f := by
  have h' (i j : J) : C i j = C j i := h.apply j i
  refine ⟨C 0 0, C 1 1, C 2 2, C 0 1, C 0 2, C 1 2, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> first | rfl | exact h' _ _

end RA18.Fourth
