import HyperbolicPlane.LeadingEstimates
import HyperbolicPlane.FrameGrowth
import HyperbolicPlane.Reduction

/-! Proposition 3.1 for the manuscript's recursively constructed reference maps. -/
namespace HyperbolicPlane.Profiles

theorem constructed_approximates (s : Seed) (twist c : ℝ) (E : Frame) (h : Admissible s twist c E) :
    Approximates s twist c E (constructed s twist c E) := by
  let g : Geometry := ⟨s,twist,c,E,.center⟩
  exact constructed_approximates_of_leading g h
    (leadingGrowth_of_frame g h (parallel_frame_growth s h.2.1 h.2.2.2.1))

end HyperbolicPlane.Profiles

namespace HyperbolicPlane
open Profiles

/-- Proposition 3.1. Every admissible seed, twist, translation speed and parallel frame
give an approximation family at all truncations and frequencies specified in §3. -/
theorem approximation (s : Seed) (twist c : ℝ) (E : Frame) (h : Admissible s twist c E) :
    ∃ A, Approximates s twist c E A := ⟨constructed s twist c E, constructed_approximates s twist c E h⟩

/-- The exact family from Proposition 3.1 discharges the construction input to §7. -/
theorem main_of_tube_inverse_correction (htube : TubeStatement) (hinverse : InverseStatement)
    (hcorr : CorrectionStatement) : MainStatement :=
  main_of_construction_tube_inverse_correction (constructed_approximates exampleSeed) htube hinverse hcorr

end HyperbolicPlane
