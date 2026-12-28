import HyperbolicPlane.DifferentialInverse

/-! The pointwise equivalence in §5, before imposing a nonzero frame determinant. -/

noncomputable section
open scoped ContDiff
namespace HyperbolicPlane.DifferentialInverse
open private partial_tangentPair from HyperbolicPlane.DifferentialInverse

theorem frame_variation_iff {F w : Surface} {p : Plane} (h : Tensor)
    (hF : ContDiffAt ℝ ∞ F p) (hw : DifferentiableAt ℝ w p) :
    metricVariation F w p = h p ↔
      let pair := fun (j : Fin 2) (u : Plane) => inner ℝ (partialD j F u) (w u)
      2 * inner ℝ (partialD 0 (partialD 0 F) p) (w p) =
        partialD 0 (pair 0) p + partialD 0 (pair 0) p - h p 0 ∧
      2 * inner ℝ (partialD 0 (partialD 1 F) p) (w p) =
        partialD 0 (pair 1) p + partialD 1 (pair 0) p - h p 1 ∧
      2 * inner ℝ (partialD 1 (partialD 1 F) p) (w p) =
        partialD 1 (pair 1) p + partialD 1 (pair 1) p - h p 2 := by
  have ht := partial_tangentPair hF hw 0 0
  have ha := partial_tangentPair hF hw 0 1
  have hb := partial_tangentPair hF hw 1 0
  have hx := partial_tangentPair hF hw 1 1
  rw [partial_commute hF 1 0] at hb
  unfold tangentPair at ht ha hb hx
  dsimp only
  constructor
  · intro he
    rw [← he]
    simp [metricVariation]
    exact ⟨by linarith only [ht], by linarith only [ha,hb], by linarith only [hx]⟩
  · rintro ⟨htt,htx,hxx⟩
    ext k
    fin_cases k
    · change 2 * inner ℝ (partialD 0 F p) (partialD 0 w p) = h p 0
      linarith only [ht,htt]
    · change inner ℝ (partialD 0 F p) (partialD 1 w p) +
        inner ℝ (partialD 1 F p) (partialD 0 w p) = h p 1
      linarith only [ha,hb,htx]
    · change 2 * inner ℝ (partialD 1 F p) (partialD 1 w p) = h p 2
      linarith only [hx,hxx]

end HyperbolicPlane.DifferentialInverse
