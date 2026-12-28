import HyperbolicPlane.TubeCoframe
import HyperbolicPlane.Approximation

/-! The actual slow tube chart and its center derivative in §4. -/
noncomputable section
open scoped ContDiff
namespace HyperbolicPlane.Profiles

/-- Coordinates in the tube are time, translation, and the two normal displacements. -/
def tubeChart (g : Geometry) (L N : ℕ) (p : V 4) : V 4 :=
  slowCurve g.seed g.speed g.c g.E L N (p 0) + p 1 • (g.c • e₁) +
    liftVec g.E (p 0) ![p 2,p 3]

theorem tubeChart_smooth (g : Geometry) (hg : Admissible g.seed g.speed g.c g.E) (L N : ℕ) :
    ContDiff ℝ ∞ (tubeChart g L N) := by
  have hΓ := slowCurve_smooth g hg L N
  have hE := hg.2.2.2.1.1
  unfold tubeChart liftVec
  simp only [Matrix.cons_val_zero,Matrix.cons_val_one]
  have hcoord (i : Fin 4) : ContDiff ℝ ∞ (fun p : V 4 => p i) := contDiff_apply (𝕜 := ℝ) (E := ℝ) i
  exact ((hΓ.comp (hcoord 0)).add ((hcoord 1).smul contDiff_const)).add
    (((hcoord 2).smul ((hE 0).comp (hcoord 0))).add
      ((hcoord 3).smul ((hE 1).comp (hcoord 0))))

/-- Difference from the limiting columns comes only from the slow velocity correction
and the derivative of the two normal columns weighted by the displacement. -/
theorem tubeChart_derivative (g : Geometry) (hg : Admissible g.seed g.speed g.c g.E) (L N : ℕ) (p v : V 4) :
    fderiv ℝ (tubeChart g L N) p v = tubeColumns g.seed g.c g.E (p 0) v +
      v 0 • (deriv (slowCurve g.seed g.speed g.c g.E L N) (p 0) - seedY g.seed g.c (p 0) +
        p 2 • deriv (fun t => g.E t 0) (p 0) + p 3 • deriv (fun t => g.E t 1) (p 0)) := by
  let γ := slowCurve g.seed g.speed g.c g.E L N
  let x := fun u : ℝ => p+u•v
  have dx : HasDerivAt x v 0 := by simpa [x] using (hasDerivAt_id (0:ℝ)).smul_const v |>.const_add p
  have hx (i : Fin 4) : HasDerivAt (fun u => x u i) (v i) 0 := hasDerivAt_pi.mp dx i
  have dγ := (((slowCurve_smooth g hg L N).differentiable (by simp) (p 0)).hasDerivAt)
  have dE (i : Fin 2) := (((hg.2.2.2.1.1 i).differentiable (by simp) (p 0)).hasDerivAt)
  have h₀ : x 0 0 = p 0 := by simp [x]
  rw [← h₀] at dγ dE
  have h₁ := (dγ.scomp (h := fun u => x u 0) 0 (hx 0)).add ((hx 1).smul_const (g.c • e₁))
  have h₂ := ((hx 2).smul ((dE 0).scomp (h := fun u => x u 0) 0 (hx 0))).add ((hx 3).smul ((dE 1).scomp (h := fun u => x u 0) 0 (hx 0)))
  have hd := ((tubeChart_smooth g hg L N).differentiable (by simp) p).hasFDerivAt
  have ht : HasDerivAt (fun u => tubeChart g L N (x u)) (fderiv ℝ (tubeChart g L N) p v) 0 := by
    have hh : x 0 = p := by simp [x]
    rw [← hh] at hd ⊢
    exact hd.comp_hasDerivAt 0 dx
  have eq := ht.unique (h₁.add h₂)
  rw [eq]
  ext k
  simp [tubeColumns,liftVec,x,Pi.smul_apply,smul_eq_mul]
  ring

end HyperbolicPlane.Profiles
