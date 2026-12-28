import HyperbolicSpace.Definitions
import Manuscript.Planar.LeadingMatrix
import HyperbolicPlane.CurlJetLimits

/- The shared definitions for this module are in HyperbolicSpace.Definitions. -/

/-! The limiting five columns in a chart with a fixed positive reference scale. -/
noncomputable section
open scoped Matrix
namespace HyperbolicPlane.Profiles.Planar

def modelSolution (g : Geometry) (a : ℝ) (p : Plane) : V 4 :=
  (observationFrame (modelDatum g a p))⁻¹ *ᵥ -(modelDatum g a p).2

end HyperbolicPlane.Profiles.Planar
