import HyperbolicPlane.ThinEmbedding
import HyperbolicPlane.Separation

namespace HyperbolicSpace
open HyperbolicPlane

/-- Corollary 7.1. Congruence is tested on the entire images, including reflections. -/
theorem noncongruentEmbeddings :
    ∀ E : AffineSubspace ℝ Ambient, Module.finrank ℝ E.direction = 2 →
    ∀ ε : ℝ, 0 < ε → ∃ F : ℕ → Surface,
      (∀ n, (∀ p, AnalyticAt ℝ (F n) p) ∧ Topology.IsEmbedding (F n) ∧
        IsProperMap (F n) ∧ Induces (F n) fermiMetric ∧
        ∀ p, ∃ y ∈ E, dist (F n p) y < ε) ∧
      Pairwise (fun i j => ∀ Q : Ambient ≃ᵢ Ambient,
        Q '' Set.range (F i) ≠ Set.range (F j)) := by
  intro E hd ε hε
  obtain ⟨F, hF, hp⟩ := separated_sequence E hd (thin_embedding E hd) hε
  refine ⟨F, fun n => ?_, hp⟩
  obtain ⟨⟨ha, he, hproper, hg⟩, ht⟩ := hF n
  exact ⟨ha, he, hproper, hg, ht⟩

end HyperbolicSpace
