import HyperbolicSpace.Definitions
import Manuscript.Cyclic.Motion
import HyperbolicSpace.FullStrip

/- The shared definitions for this module are in HyperbolicSpace.Definitions. -/

/-! The orthogonal part of the target motion in the block coordinates
of §11. It replaces the last circle by its negative conjugate and cycles
the other circles, leaving the two axial coordinates unchanged. -/
noncomputable section
open HyperbolicSpace HyperbolicSpace.Blocks
namespace Manuscript.Cyclic
variable {r n : ℕ}

theorem unblock_block (v : Space r) : unblock r (blockMap r v) = v := by
  funext i k
  change v ((blockIndex r) ((blockIndex r).symm (i,k))).1
    ((blockIndex r) ((blockIndex r).symm (i,k))).2 = _
  rw [Equiv.apply_symm_apply]

theorem Q_block (v : Space (n+1)) : Q n (blockMap _ v) = blockMap _ (turn n v) := by
  change blockMap _ (turn n (unblock _ (blockMap _ v))) = _
  rw [unblock_block]

end Manuscript.Cyclic
