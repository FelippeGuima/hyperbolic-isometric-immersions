import HyperbolicSpace.Definitions
import HyperbolicSpace.Metric

/- The shared definitions for this module are in HyperbolicSpace.Definitions. -/

/-! The intrinsic metric referred to as complete in §11. First bound the
coordinate variation of each smooth piece by its Riemannian length.
A piece may be traversed in either direction. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open Set Filter Topology
open scoped ContDiff
open HyperbolicSpace
namespace Manuscript.Intrinsic

variable {r : ℕ}

variable {γ : ℝ → Point r} {a b : ℝ}

end Manuscript.Intrinsic
