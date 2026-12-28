import HyperbolicPlane.TubeChart
import HyperbolicPlane.TubeTail

/-! The first oscillation lies on the normal slice; the higher oscillations give (4.3). -/
noncomputable section
open scoped ContDiff
namespace HyperbolicPlane.Profiles
open CollarRecursion

def firstDisplacement (g : Geometry) (L N : ℕ) (p : Plane) : V 2 :=
  coordinates g.E p.1 (gluedTerm g L N 1 p).2

def tubeParameter (g : Geometry) (L N : ℕ) (p : Plane) : V 4 :=
  ![p.1,p.2,firstDisplacement g L N p 0,firstDisplacement g L N p 1]

theorem firstDisplacement_lift (g : Geometry) (hg : Admissible g.seed g.speed g.c g.E)
    (L N : ℕ) (p : Plane) : liftVec g.E p.1 (firstDisplacement g L N p) = (gluedTerm g L N 1 p).2 := by
  let cell := cellAt p.1
  let G := inCell g cell
  let k : ℝ := N*(multiplier cell : ℝ)
  have hn := first_profile_normal G hg L p.1 (k*p.2)
  have he := gluedTerm_on_cell g hg L N 1 cell p (cellAt_spec _)
  apply lift_coordinates_of_normal hg.2.2.2.1
  all_goals rw [he]; change dot _ (k⁻¹^1 • (coefficients G L).U 1 (p.1,k*p.2)) = 0
  · change _ ⬝ᵥ _ = _; rw [dotProduct_smul]; exact mul_eq_zero_of_right _ hn.1
  · change _ ⬝ᵥ _ = _; rw [dotProduct_smul]; exact mul_eq_zero_of_right _ hn.2

theorem tubeChart_parameter (g : Geometry) (hg : Admissible g.seed g.speed g.c g.E)
    (L N : ℕ) (p : Plane) : tubeChart g L N (tubeParameter g L N p) =
      slowCurve g.seed g.speed g.c g.E L N p.1 + (g.c*p.2) • e₁ + (gluedTerm g L N 1 p).2 := by
  have hW : ![firstDisplacement g L N p 0,firstDisplacement g L N p 1] = firstDisplacement g L N p := by
    funext i; fin_cases i <;> rfl
  change slowCurve g.seed g.speed g.c g.E L N p.1 + p.2 • g.c • e₁ +
      liftVec g.E p.1 ![firstDisplacement g L N p 0,firstDisplacement g L N p 1] = _
  rw [hW,firstDisplacement_lift g hg,smul_smul,mul_comm p.2]

theorem tube_position_split (g : Geometry) (hg : Admissible g.seed g.speed g.c g.E)
    (L N : ℕ) (hL : 1 ≤ L) (p : Plane) :
    (constructed g.seed g.speed g.c g.E).F L N p =
      WithLp.toLp 2 (tubeChart g L N (tubeParameter g L N p) + oscillationTail g L N 2 p) := by
  let cell := cellAt p.1
  let k : ℝ := N*(multiplier cell : ℝ)
  have he := (constructed_expansion _ _ _ _ hg L N).position cell p (cellAt_spec _)
  rw [he]
  apply congrArg (WithLp.toLp 2)
  rw [tubeChart_parameter g hg]
  have hterm (i : ℕ) := congrArg Prod.snd (gluedTerm_on_cell g hg L N i cell p (cellAt_spec _))
  have hb : Finset.Icc 1 L = insert 1 (Finset.Icc 2 L) := by
    ext i; simp only [Finset.mem_Icc,Finset.mem_insert]; omega
  rw [hb,Finset.sum_insert (by simp)]
  unfold oscillationTail
  simp only [hterm,add_assoc]
  rfl

end HyperbolicPlane.Profiles
