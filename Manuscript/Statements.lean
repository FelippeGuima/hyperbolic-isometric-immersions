import HyperbolicSpace.Definitions
import Manuscript.SeriesInput
import Manuscript.GraphInput

/- The shared definitions for this module are in HyperbolicSpace.Definitions. -/

/-! The full family, using the same expansion in all clauses. -/
noncomputable section
namespace Manuscript
open IndependentApproximation

theorem agreementSeries : Proposition31 ↔ IndependentApproximation.Proposition31 := by
  constructor
  · intro h c h₀ h₁ χ hχ lam hl Ω hΩ L hL
    obtain ⟨P,hP⟩ := h c h₀ h₁ χ hχ lam hl Ω hΩ
    exact ⟨P L,hP L hL⟩
  · intro h c h₀ h₁ χ hχ lam hl Ω hΩ
    choose P hP using fun L : ℕ => h c h₀ h₁ χ hχ lam hl Ω hΩ (max 2 L) (le_max_left ..)
    refine ⟨P,fun L hL => ?_⟩
    simpa only [max_eq_right hL] using hP L

theorem agreementGraph (F : IndependentGraph.Family) :
    StableGraph F ↔ IndependentGraph.Proposition4_1 F := by
  simp only [StableGraph, IndependentGraph.Proposition4_1, IndependentGraph.graphOverPlane_iff_range]

end Manuscript
