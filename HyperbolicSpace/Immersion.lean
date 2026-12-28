import HyperbolicSpace.AnnulusCore
import HyperbolicSpace.Assembly

open scoped ContDiff

namespace HyperbolicSpace

/-- Theorem B for n = r+1. All covariant derivatives of the second
fundamental form, starting at order zero, are bounded on the entire space. -/
theorem theoremB :
    ∀ r : ℕ, 1 ≤ r → ∃ F : Point r → Target r,
      ContDiff ℝ ∞ F ∧ Isometric F ∧ BoundedForm F := by
  intro r hr
  exact immersion_of_core Warp.canCore hr

end HyperbolicSpace
