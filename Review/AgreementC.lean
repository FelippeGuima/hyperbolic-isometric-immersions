import Review.IndependentC
import HyperbolicSpace.Definitions

namespace HyperbolicSpace
open HyperbolicPlane

/-- Mazur–Ulam identifies the isometry quantifier with all rotations,
reflections and translations in the independent formulation. -/
theorem congruence_agrees (S T : Set Ambient) :
    (∀ Q : Ambient ≃ᵢ Ambient, Q '' S ≠ T) ↔ ¬ IndependentC.Congruent S T := by
  constructor
  · rintro h ⟨Q, b, he⟩
    exact h (Q.toIsometryEquiv.trans (IsometryEquiv.addRight b)) he
  · intro h Q he
    apply h
    refine ⟨Q.toRealLinearIsometryEquiv, Q 0, ?_⟩
    simpa only [IsometryEquiv.toRealLinearIsometryEquiv_apply, sub_add_cancel] using he

/-- Comparison with the standalone formulation, retaining the very same sequence. -/
theorem agreementC :
    (∀ E : AffineSubspace ℝ Ambient, Module.finrank ℝ E.direction = 2 →
    ∀ ε : ℝ, 0 < ε → ∃ F : ℕ → Surface,
      (∀ n, (∀ p, AnalyticAt ℝ (F n) p) ∧ Topology.IsEmbedding (F n) ∧
        IsProperMap (F n) ∧ Induces (F n) fermiMetric ∧
        ∀ p, ∃ y ∈ E, dist (F n p) y < ε) ∧
      Pairwise (fun i j => ∀ Q : Ambient ≃ᵢ Ambient,
        Q '' Set.range (F i) ≠ Set.range (F j))) ↔ IndependentC.statement := by
  constructor
  · intro h E hd ε hε
    obtain ⟨F, hF, hp⟩ := h E hd ε hε
    refine ⟨F, fun n => ?_, fun i j hij => (congruence_agrees _ _).mp (hp hij)⟩
    obtain ⟨ha, he, hproper, hg, ht⟩ := hF n
    exact ⟨⟨fun p _ => ha p, he, hproper, hg⟩, ht⟩
  · intro h E hd ε hε
    obtain ⟨F, hF, hp⟩ := h E hd ε hε
    refine ⟨F, fun n => ?_, fun i j hij => (congruence_agrees _ _).mpr (hp hij)⟩
    obtain ⟨⟨ha, he, hproper, hg⟩, ht⟩ := hF n
    exact ⟨fun p => ha p trivial, he, hproper, hg, ht⟩

end HyperbolicSpace
