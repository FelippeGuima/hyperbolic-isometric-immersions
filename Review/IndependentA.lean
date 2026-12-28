import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IndependentA

/-- All global Fermi coordinates (t, s) from the start of Section 3. -/
abbrev Plane := ℝ × ℝ

abbrev Ambient := EuclideanSpace ℝ (Fin 4)

/-- The bilinear form dt² + cosh²(t) ds² at p, on tangent vectors u and v. -/
noncomputable def metric (p u v : Plane) : ℝ :=
  u.1 * v.1 + Real.cosh p.1 ^ 2 * u.2 * v.2

/-- The differential pulls the Euclidean inner product back to the Fermi metric.
Theorem A requires analyticity everywhere, so this uses actual derivatives.
Positive definiteness of the metric forces the differential to be injective. -/
def PreservesMetric (F : Plane → Ambient) : Prop :=
  ∀ p u v : Plane, inner ℝ (fderiv ℝ F p u) (fderiv ℝ F p v) = metric p u v

/-- Properness in the sense of Section 1. -/
def Proper (F : Plane → Ambient) : Prop :=
  ∀ K : Set Ambient, IsCompact K → IsCompact (F ⁻¹' K)

/-- Theorem A after returning to the original Fermi coordinates in Section 7. -/
def theoremA : Prop :=
  ∃ F : Plane → Ambient, AnalyticOnNhd ℝ F Set.univ ∧
    Topology.IsEmbedding F ∧ Proper F ∧ PreservesMetric F

end IndependentA
