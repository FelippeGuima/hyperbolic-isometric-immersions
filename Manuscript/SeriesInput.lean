import HyperbolicSpace.Definitions
import Mathlib

/- The shared definitions for this module are in HyperbolicSpace.Definitions. -/

/-!
Independent reading of §3, Proposition 3.1.  The last declaration
`Proposition31` is the proposition to prove, with no proof supplied.
-/
noncomputable section
open Set
open scoped ContDiff RealInnerProductSpace

namespace IndependentApproximation

/-- The hypotheses on χ and λ are their specifications in §3.
The stronger twist bound of §5 is not used in Proposition 3.1.
The *same* family witnesses the identities and every derivative estimate. -/
def Proposition31 : Prop :=
  ∀ c : ℝ, 0 < c → c < 1 → ∀ χ : ℝ → ℝ, cutoff χ →
  ∀ lam : ℝ → ℝ, balanced lam → ∀ Ω : ℝ, 0 < Ω →
  ∀ L : ℕ, 2 ≤ L → ∃ P : ℕ → Expansion,
    (∀ N : ℕ, 1 ≤ N → ansatz c Ω χ lam L N (P N)) ∧
    profileBounds L P ∧ defectBounds c L P ∧ mapBounds P ∧ slowBounds c P

end IndependentApproximation
