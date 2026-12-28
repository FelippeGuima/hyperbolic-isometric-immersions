import HyperbolicSpace.Definitions
import Manuscript.Planar.FiniteOrder
import Manuscript.Planar.Approximation

/- The shared definitions for this module are in HyperbolicSpace.Definitions. -/

/-! Proposition 5.1 at the actual §3 approximations, including the fixed-speed form. -/
noncomputable section
namespace HyperbolicPlane.Profiles.Planar

theorem inverse_at_twist (s : Seed) {c Ω : ℝ}
    (hc : 0 < c) (hc1 : c < 1) (hΩ : 0 < Ω) (ht : StrongTwist (Data s c Ω)) :
    HasUniformInverse (constructed s Ω c normalFrame).F := by
  have hg := admissible s hΩ hc hc1
  exact uniformInverse_of_separation (A := constructed s Ω c normalFrame) (s := s) (Ω := Ω) hc hc1 (constructed_approximates s Ω c normalFrame hg)
    (half_pos (leadingMargin_pos (Data s c Ω) hg)) (planar_separation (Data s c Ω) hg ht)
    (angularOrder s c Ω hc hc1 hΩ ht).1

theorem inverse : Proposition51 := by
  intro s c hc hc1
  obtain ⟨Ω,hΩ,ht⟩ := chooseTwist s c hc hc1
  exact ⟨Ω,hΩ,inverse_at_twist s hc hc1 hΩ ht⟩

/-- Joint conclusion with the same family and the same choice of speed. -/
theorem joint (s : Seed) (c : ℝ) (hc : 0 < c) (hc1 : c < 1) :
    ∃ Ω > (0 : ℝ), StrongTwist (Data s c Ω) ∧
      let A := constructed s Ω c normalFrame
      Approximates s Ω c normalFrame A ∧ HasUniformInverse A.F ∧
      FiniteTypeConclusion A.F ∧ DefinedFrames A.F := by
  obtain ⟨Ω,hΩ,ht⟩ := chooseTwist s c hc hc1
  exact ⟨Ω,hΩ,ht,constructed_approximates s Ω c normalFrame (admissible s hΩ hc hc1),
    inverse_at_twist s hc hc1 hΩ ht, angularOrder s c Ω hc hc1 hΩ ht⟩

end HyperbolicPlane.Profiles.Planar
