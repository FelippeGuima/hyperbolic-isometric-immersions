import HyperbolicSpace.Words

/-! A scale of smooth functions for the relative Newton iteration.
The bound on derivatives of order n is C exp(A n²). -/

noncomputable section
open scoped ContDiff

namespace HyperbolicSpace.Annulus

def wt (A : ℝ) (n : ℕ) : ℝ := Real.exp (A * (n : ℝ)^2)

structure Control (A C : ℝ) (f : Scalar) : Prop where
  nonneg : 0 ≤ C
  smooth : ContDiff ℝ ∞ f
  bound : ∀ (l : List Bool) (p : Plane), |pd l f p| ≤ C * wt A l.length

end HyperbolicSpace.Annulus
