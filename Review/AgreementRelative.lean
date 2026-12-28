import Manuscript.Relative.Statement
import Review.IndependentRelative

/-! The reader's §8.3 formulation was adopted as the public definition. -/
namespace Manuscript.Relative

theorem relative_agrees : relativeAnnulus ↔ IndependentRelative.relativeAnnulus :=
  Iff.rfl

end Manuscript.Relative
