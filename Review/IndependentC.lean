import Mathlib

namespace IndependentC

/-- The global Fermi chart, with coordinates (t,s). -/
abbrev Plane := ℝ × ℝ

abbrev Ambient := EuclideanSpace ℝ (Fin 4)

/-- The source metric is dt² + cosh²(t) ds² in this chart. -/
def Embeds (F : Plane → Ambient) : Prop :=
  AnalyticOnNhd ℝ F Set.univ ∧
  Topology.IsEmbedding F ∧
  IsProperMap F ∧
  ∀ p v w : Plane, inner ℝ (fderiv ℝ F p v) (fderiv ℝ F p w) =
    v.1 * w.1 + Real.cosh p.1 ^ 2 * v.2 * w.2

/-- Congruence of images allows every orthogonal transformation and translation. -/
def Congruent (S T : Set Ambient) : Prop :=
  ∃ (Q : Ambient ≃ₗᵢ[ℝ] Ambient) (b : Ambient), (fun z => Q z + b) '' S = T

/-- Corollary on noncongruent embeddings, Section 7. -/
def statement : Prop :=
  ∀ E : AffineSubspace ℝ Ambient, Module.finrank ℝ E.direction = 2 →
  ∀ ε : ℝ, 0 < ε →
  ∃ F : ℕ → Plane → Ambient,
    (∀ i, Embeds (F i) ∧ ∀ p, ∃ y ∈ E, dist (F i p) y < ε) ∧
    Pairwise (fun i j => ¬ Congruent (Set.range (F i)) (Set.range (F j)))

end IndependentC
