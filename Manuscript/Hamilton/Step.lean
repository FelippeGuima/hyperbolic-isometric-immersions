import Manuscript.Hamilton.Data

/-! Local estimates for the smoothed Newton iteration. -/
noncomputable section
open Set Filter Real
open scoped Topology
namespace Manuscript.Hamilton

universe u v
variable {E : Type u} [AddCommGroup E] [Module ℝ E]
  {F : Type v} [AddCommGroup F] [Module ℝ F]
  (e : ℕ → Seminorm ℝ E) (f : ℕ → Seminorm ℝ F) (Φ : E → F) (p : E)

/-- Control the error of replacing a direction v realizing z by a smaller,
smoothed correction h. The grade k is fixed before selecting m. -/
def TaylorControl [TopologicalSpace F] (k m : ℕ) (r C : ℝ) : Prop :=
  ∀ x h v z, e m (x-p) ≤ r → e m (x+h-p) ≤ r → hasVariation Φ x v z →
    f k (Φ (x+h) - Φ x - z) ≤ C * ((e m h)^2 + e m (h-v))

/-- The first two bounds control the size of each step. The last one
controls the new residual by the smoothing error and the square of the old residual. -/
def NewtonControl (k m d : ℕ) (r : ℝ) (H : ℝ → E → F → E) : Prop :=
  ∀ n : ℕ, d ≤ n → ∃ C ≥ (1:ℝ), ∀ t ≥ (0:ℝ), ∀ x y,
    e m (x-p) ≤ r → f k (y-Φ x) ≤ r →
      let h := H t x y
      e n h ≤ C * exp (((n:ℝ)+d)*t) * f k (y-Φ x) ∧
      e m h ≤ C * exp ((d:ℝ)*t) * f k (y-Φ x) ∧
      (e m (x+h-p) ≤ r → f k (y-Φ (x+h)) ≤
        C * (exp (((d:ℝ)-n)*t) * (1 + e n x + f n y) +
          exp ((2*(d:ℝ))*t) * (f k (y-Φ x))^2))

end Manuscript.Hamilton
