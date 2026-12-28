import HyperbolicSpace.FullStrip
import HyperbolicSpace.Change
import HyperbolicSpace.Extend

/-! Local-to-global implication in §§10–11. The remaining input is the
annulus in coordinates with angular period 2π. -/

open scoped ContDiff

namespace HyperbolicSpace

theorem immersion_of_core (h : Blocks.CanCore) {r : ℕ} (hr : 1 ≤ r) :
    ∃ F : Point r → Target r, ContDiff ℝ ∞ F ∧ Isometric F ∧ BoundedForm F :=
  immersion_of_strip (Blocks.hasStrip_of_change hr
    (Blocks.canChange_of_transition (Blocks.canTransition_of_core h) r))

end HyperbolicSpace
