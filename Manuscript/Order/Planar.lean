import Manuscript.Order.Uniform
import Manuscript.Planar.Inverse

/-! The same choice of J works in the angular lower bound and in both
derivative counts of the rational inverse, uniformly over the truncations. -/
noncomputable section
namespace HyperbolicPlane.Profiles.Planar

theorem common_order (s : Seed) {c Ω : ℝ}
    (hc : 0 < c) (hc1 : c < 1) (hΩ : 0 < Ω) (ht : StrongTwist (Data s c Ω)) :
    JetAlgebra.Order.CommonOrder (constructed s Ω c normalFrame).F := by
  have hg := admissible s hΩ hc hc1
  have ha := constructed_approximates s Ω c normalFrame hg
  have hf := (angularOrder s c Ω hc hc1 hΩ ht).1
  exact JetAlgebra.Order.common_order _
    (fun L hL N hN => ((ha L (by omega)).1 N hN).smooth)
    (physicalMargins_of_separation (A := constructed s Ω c normalFrame) (s := s) (Ω := Ω)
      hc hc1 ha (half_pos (leadingMargin_pos (Data s c Ω) hg))
      (planar_separation (Data s c Ω) hg ht) hf) hf

end HyperbolicPlane.Profiles.Planar
