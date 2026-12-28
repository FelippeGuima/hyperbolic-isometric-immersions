import Manuscript.Preliminaries.Canonical
import Manuscript.Preliminaries.Reconstruction
import Manuscript.Preliminaries.Gauss

/-! The compatibility criterion with a smooth nonzero representative supplied by the patch. -/

open Set
open scoped ContDiff
namespace HyperbolicPlane.Preliminaries

theorem patch_compatibility {U : Set Plane} {F : Surface} {w : OneForm} {h : Tensor}
    (ho : IsOpen U) (hF : ContDiffOn ℝ ∞ F U)
    (hi : ∀ p ∈ U, Function.Injective (fderiv ℝ F p))
    (hr : ∀ p ∈ U, FullRank F p) (hw : ContDiffOn ℝ ∞ w U) (hh : ContDiffOn ℝ ∞ h U) :
    ContDiffOn ℝ ∞ (canonicalQ F) U ∧
      (∀ p ∈ U, canonicalQ F p ≠ 0 ∧ shape F p (canonicalQ F p) = 0) ∧
      ((∀ p ∈ U, Compatible F w (h p) (canonicalQ F p) p) ↔
        ∃ V : Surface, ContDiffOn ℝ ∞ V U ∧ EqOn (paired F V) w U ∧ EqOn (metricVariation F V) h U ∧
          ∀ W : Surface, ContDiffOn ℝ ∞ W U → EqOn (paired F W) w U →
            EqOn (metricVariation F W) h U → EqOn W V U) := by
  have hn (p) (hp : p ∈ U) := canonicalQ_ne (hi p hp) (hr p hp)
  have hQ (p) (hp : p ∈ U) := shape_canonicalQ (hi p hp)
  exact ⟨fun p hp => (smooth_canonicalQ (hF.contDiffAt (ho.mem_nhds hp))
    (hi p hp)).contDiffWithinAt, fun p hp => ⟨hn p hp, hQ p hp⟩,
    compatibility_on_iff ho hF hi hr hw hh hn hQ⟩

end HyperbolicPlane.Preliminaries
