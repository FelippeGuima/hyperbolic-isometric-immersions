import Manuscript.Planar.PlaneTheorem
import Manuscript.Order.Exact
import Manuscript.Ancillary.FrameGeometry
import Manuscript.Join.Interpolation
import Manuscript.Representation.Annulus

/-! Two intermediate conclusions of §§5 and 10, with their dependencies discharged. -/

noncomputable section
open scoped ContDiff Matrix

namespace HyperbolicPlane.JetAlgebra.Order
open Preliminaries.FrameGeometry DifferentialInverse

/-- The very same rational operator has the quantitative guard used to
obtain the uniform bounds, and is defined at every regular smooth jet. -/
theorem regular_inverse (J : ℕ) : ∃ R : RationalOperator (J+2) (2*J+6),
    R.RightInverse ∧
    (∀ a k i, ∃ e : ℕ, ∀ F p (δ : ℝ), 0 < δ → δ ≤ 1 → ContDiffAt ℝ ∞ F p →
      regularRegion J F p δ →
      δ ^ e ≤ |MvPolynomial.eval (jet (2*J+6) F p) (R.den a k i)|) ∧
    (∀ F p, ContDiffAt ℝ ∞ F p → Δ F p ≠ 0 → Profiles.detQ F p ≠ 0 →
      jetSum J (Profiles.clearedCurl F) p ≠ 0 →
      ∀ a k i, MvPolynomial.eval (jet (2*J+6) F p) (R.den a k i) ≠ 0) := by
  obtain ⟨R,hR,hb⟩ := exact_inverse J
  refine ⟨R,hR,hb,?_⟩
  intro F p hF ha hd hs a k i
  have hdet : (Profiles.frameMatrix F p).det ≠ 0 := by
    rw [double_delta]
    exact mul_ne_zero two_ne_zero ha
  let δ := min 1 (min |(Profiles.frameMatrix F p).det|
    (min |Profiles.detQ F p| |jetSum J (Profiles.clearedCurl F) p|))
  have hδ : 0 < δ := lt_min zero_lt_one
    (lt_min (abs_pos.mpr hdet) (lt_min (abs_pos.mpr hd) (abs_pos.mpr hs)))
  have hz : regularRegion J F p δ :=
    ⟨(min_le_right ..).trans (min_le_left ..),
      (min_le_right ..).trans ((min_le_right ..).trans (min_le_left ..)),
      (min_le_right ..).trans ((min_le_right ..).trans (min_le_right ..))⟩
  obtain ⟨e,he⟩ := hb a k i
  exact abs_pos.mp ((pow_pos hδ e).trans_le (he F p δ hδ (min_le_left ..) hF hz))

end HyperbolicPlane.JetAlgebra.Order

namespace Manuscript.Join

/-- The relative correction needed for a single period is available for
all admissible widths and all pairs in a neighborhood of the diagonal. -/
theorem one_period_unconditional {v₀ δ : ℝ} (hw : validWidth v₀)
    (hδ : 0 < δ) (hd : δ < v₀) : localStep δ := by
  exact one_period Relative.relative hw hδ hd

end Manuscript.Join

namespace Manuscript
open HyperbolicPlane HyperbolicPlane.Profiles.Planar Filter

/-- In §7, a single truncation and a single constant work along the entire
tail of frequencies, before selecting pairwise noncongruent images. -/
theorem all_large_frequencies {c : ℝ} {χ : ℝ → ℝ} (hc : 0 < c) (hc1 : c < 1)
    (hχ : IndependentApproximation.cutoff χ) :
    ∃ Ω > (0 : ℝ), StrongTwist (Data (makeSeed hχ) c Ω) ∧
      ∃ L ≥ 4, ∃ C > (0 : ℝ), ∀ᶠ N in atTop, ∃ F,
        CorrectedGraph (makeSeed hχ) c (constructed (makeSeed hχ) Ω c normalFrame) L N C F := by
  obtain ⟨Ω,hΩ,ht,ha,hg,hi⟩ := inputs hc hc1 hχ
  exact ⟨Ω,hΩ,ht,fixed_index_realizations hc hc1 ha hg hi⟩

end Manuscript
