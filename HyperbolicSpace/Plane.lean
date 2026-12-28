import HyperbolicPlane.AnalyticCorrection

namespace HyperbolicSpace
open HyperbolicPlane

/-- Theorem A, using the previously formalized analytic construction. -/
theorem theoremA :
    ∃ F : Surface, (∀ p, AnalyticAt ℝ F p) ∧ Topology.IsEmbedding F ∧
      IsProperMap F ∧ Induces F fermiMetric :=
  HyperbolicPlane.mainTheorem

end HyperbolicSpace
