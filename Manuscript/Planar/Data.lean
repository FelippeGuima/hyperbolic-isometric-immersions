import HyperbolicSpace.Definitions
import Manuscript.Seed
import Manuscript.Balance
import HyperbolicPlane.GramGrowth
import HyperbolicPlane.LeadingWeights

/- The shared definitions for this module are in HyperbolicSpace.Definitions. -/

/-! Section 3 of version 9i. The coefficients, mean, angular primitive
and translation-independent series algebra use the original project.
The geometric data and every recursive call below use the planar curve
and the balanced arctangent loop. -/
noncomputable section
open scoped Matrix ContDiff
namespace HyperbolicPlane.Profiles.Planar
open IndependentApproximation (Y ψ balanceRoot)

end HyperbolicPlane.Profiles.Planar
