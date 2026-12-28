import Manuscript.Hamilton.Data
import Review.IndependentRelative

/-! Identity of the definitions, including the four universe parameters.
The common convention is the exponential weighted sum grading of sequences. -/
namespace Manuscript.Hamilton

universe u v w z

theorem submersion_agrees :
    metricSubmersion.{u,v,w,z} ↔ IndependentRelative.Hamilton.metricSubmersion.{u,v,w,z} :=
  Iff.rfl

end Manuscript.Hamilton
