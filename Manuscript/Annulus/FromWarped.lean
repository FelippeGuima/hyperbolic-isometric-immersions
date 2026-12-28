import Manuscript.Annulus.Transition
import HyperbolicSpace.Change
import HyperbolicSpace.FullStrip

/-! Reduction of Theorem B to the full annulus proposition. The rescaling
uses §11's exponential profiles. The last step reuses the long-strip proof,
with two changes per horizontal axis and a common period of height log 9. -/
open scoped ContDiff
open HyperbolicSpace

namespace Manuscript

theorem theoremB_of_warped : Proposition103 →
    ∀ r : ℕ, 1 ≤ r → ∃ F : Point r → Target r,
      ContDiff ℝ ∞ F ∧ Isometric F ∧ BoundedForm F := by
  intro H r hr
  exact immersion_of_strip (Blocks.hasStrip_of_change hr
    (Blocks.canChange_of_transition (Annular.canTransition_of_warped H) r))

end Manuscript
