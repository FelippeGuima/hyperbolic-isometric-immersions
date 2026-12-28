import Manuscript.Ancillary.Periods
import Manuscript.Planar.Approximation

/-! Application of the §6 opening argument to exactly the planar
recursive construction that supplies the input for the correction. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open Filter
open HyperbolicPlane.Profiles.Planar
open IndependentApproximation (cutoff seedMap balanceRoot_balanced)
namespace Manuscript
open ApproximationLimits

theorem planar_opening {c Ω : ℝ} {χ : ℝ → ℝ} {L : ℕ}
    (hc : 0 < c) (hc1 : c < 1) (hχ : cutoff χ) (hΩ : 0 < Ω) (hL : 2 ≤ L) :
    let A := constructed (makeSeed hχ) Ω c normalFrame
    TendstoUniformly (A.F L) (seedMap c) atTop ∧
    TendstoUniformly (fun N => gram (A.F L N)) (desired c) atTop ∧
    ∀ᶠ N in atTop, ¬ (∀ p, AnalyticAt ℝ (A.F L N) p) :=
  opening hc hc1 (planeEstimates hc hc1 hχ balanceRoot_balanced hΩ) hL

end Manuscript
