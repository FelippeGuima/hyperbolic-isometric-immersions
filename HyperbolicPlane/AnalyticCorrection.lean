import HyperbolicPlane.GaussianInitialization
import HyperbolicPlane.UniformInverse
import HyperbolicPlane.Embeddedness

noncomputable section
open scoped ContDiff
namespace HyperbolicPlane

/-- Proposition 6.1. Start the Newton iteration with the variable-scale Gaussian
smoothing of a single real reference map for each sufficiently large N. -/
theorem analyticCorrection (g : Tensor) (F : Family) (hs : ∀ L : ℕ, ∀ N ≥ 2, ContDiff ℝ ∞ (F L N))
    (L₀ : ℕ) (hc : CorrectionData g F L₀) (he : RealError g F L₀) :
    ∀ A : ℝ, 0 < A → CorrectionConclusion g F A :=
  correction_of_initialization gaussian_initialization g F hs L₀ hc he

/-- The Main Theorem, obtained by correcting the constructed embeddings and
pulling their metric back to the original global Fermi chart. -/
theorem mainTheorem :
    ∃ F : Surface, (∀ p, AnalyticAt ℝ F p) ∧ Topology.IsEmbedding F ∧
      IsProperMap F ∧ Induces F fermiMetric :=
  main_of_inverse_correction differentialInverse analyticCorrection

end HyperbolicPlane
