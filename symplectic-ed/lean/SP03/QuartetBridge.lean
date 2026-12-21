module
public import SP03.QuartetLine

/-! Disjoint counts at one, two and three neighbors. -/
@[expose] public section
noncomputable section
namespace SP03.Quartet
open Matrix Matching
open Triple.Packets (mobile_tail double with_one)
variable {m n i j k : ℕ}

def neighbors (X : ComplexMat (m+1)) : Finset (Fin m) := by
  classical
  exact Finset.univ.filter (fun i : Fin m => hit X 0 i.succ)

theorem marked_neighbors {X : ComplexMat (n+i+1)} {s : Fan.Partners i n}
    (h : Fan.Mark s X) : (neighbors X).card=i := by
  classical
  have k : neighbors X=s.val := by ext y; simp [neighbors,h y]
  rw [k,s.property]

theorem one_neighbor {X : ComplexMat (m+1)} {s : Fin m} (h : tag s.succ.val X) :
    (neighbors X).card=1 := by
  classical
  have k : neighbors X={s} := by
    ext y
    simp [neighbors,h 0 y.succ rfl (by simp),Fin.val_inj]
  rw [k,Finset.card_singleton]

theorem groups (s : Supply (n+2) i) (a : Fan.Front 2 (n+1) j)
    (b : Supply n k) :
    bridges 1 (n+4) ((n+3)*(8*i)+(n+3).choose 2*j+(n+3).choose 3*(512*k)) := by
  have t := Fan.options_all (by decide : 0<2) a
  have q := Fan.options_all (by decide : 0<3)
    (n:=n) (l:=8^3*k) (fun _ h => Fan.at_front family h b)
  have r := double (n:=n+1) s
  have f := combine r t (by
    rintro X ⟨p,e⟩ ⟨u,g⟩
    exact absurd ((one_neighbor e).symm.trans (marked_neighbors (n:=n+1) (i:=2) (s:=u) g)) (by decide))
  refine forget (combine f q ?_)
  rintro X (⟨p,e⟩|⟨u,g⟩) ⟨w,d⟩
  · exact absurd ((one_neighbor e).symm.trans (marked_neighbors (s:=w) d)) (by decide)
  · exact absurd ((marked_neighbors (n:=n+1) (i:=2) (s:=u) g).symm.trans (marked_neighbors (s:=w) d)) (by decide)

theorem four_cross : bridges 1 4 5696 :=
  groups (n:=0) (i:=24) (j:=384*4) (k:=1) (diagonal_points 2)
    (mobile_tail tiles_one) (diagonal_points 0)

theorem rank_four_step : 4*edDegree 3+5696 ≤ edDegree 4 :=
  Triple.count_bridges (n:=2) four_cross

theorem rank_four : 7872 ≤ edDegree 4 := by
  have := Triple.Asym.rank_three
  have := rank_four_step
  omega

end SP03.Quartet
