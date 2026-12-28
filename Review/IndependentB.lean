import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.SpecialFunctions.Exp

/-! Independent statement of Theorem B. The dimension is n = r + 1. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section
open scoped ContDiff

namespace IndependentB

abbrev Hor (r : ℕ) := ℝ × (Fin r → ℝ)
abbrev Ambient (r : ℕ) := EuclideanSpace ℝ (Fin (2 * (r + 1)))
abbrev Index (r : ℕ) := Option (Fin r)

variable {r : ℕ}

/-- Orthonormal frame for dt² + exp(2t) ∑ dxᵢ² in §11.
The radial index is none and the horizontal indices are some i. -/
def frame (p : Hor r) : Index r → Hor r
  | none => (1, 0)
  | some i => (0, fun j => if i = j then Real.exp (-p.1) else 0)

/-- The image of the frame under the differential of F. -/
def tangent (F : Hor r → Ambient r) (p : Hor r) (i : Index r) : Ambient r :=
  fderiv ℝ F p (frame p i)

/-- Orthonormal images of the entire frame give an inner product preserving
and therefore injective differential at every point. -/
def isometric (F : Hor r → Ambient r) : Prop :=
  ∀ (p : Hor r) (i j : Index r),
    inner ℝ (tangent F p i) (tangent F p j) = if i = j then 1 else 0

/-- Orthogonal projection onto the normal space for an isometric immersion. -/
def normal (F : Hor r → Ambient r) (p : Hor r) (v : Ambient r) : Ambient r :=
  v - ∑ i : Index r, inner ℝ v (tangent F p i) • tangent F p i

/-- Coefficient of Eₖ in the Levi-Civita derivative ∇_{Eᵢ} Eⱼ.
The nonzero derivatives are ∇_{Eₐ} E₀ = Eₐ and ∇_{Eₐ} Eₐ = -E₀
for horizontal a and radial 0. -/
def gamma : Index r → Index r → Index r → ℝ
  | some a, none, some b => if a = b then 1 else 0
  | some a, some b, none => if a = b then -1 else 0
  | _, _, _ => 0

/-- Frame components, in the fixed Euclidean ambient coordinates. -/
abbrev Components (r k : ℕ) := Hor r → (Fin k → Index r) → Ambient r

/-- The second fundamental form in the moving frame. -/
def alpha (F : Hor r → Ambient r) : Components r 2 :=
  fun p I => normal F p
    (fderiv ℝ (fun q => tangent F q (I 1)) p (frame p (I 0)))

/-- Differentiate the normal value using the normal connection, then
subtract the Levi-Civita correction for each covariant input. -/
def covariant (F : Hor r → Ambient r) {k : ℕ} (T : Components r k) :
    Components r (k + 1) :=
  fun p I =>
    let J : Fin k → Index r := Fin.tail I
    normal F p (fderiv ℝ (fun q => T q J) p (frame p (I 0))) -
      ∑ a : Fin k, ∑ b : Index r, gamma (I 0) (J a) b • T p (Function.update J a b)

/-- The derivative order counts from the undifferentiated form at zero. -/
def alphaDeriv (F : Hor r → Ambient r) : (m : ℕ) → Components r (m + 2)
  | 0 => alpha F
  | m + 1 => covariant F (alphaDeriv F m)

/-- A finite bound for each order, uniform in the base point and the indices.
In an orthonormal frame there are only (r+1)^(m+2) components at order m,
so this is equivalent to boundedness of the full tensor norm. -/
def boundedGeometry (F : Hor r → Ambient r) : Prop :=
  ∀ m : ℕ, ∃ C : ℝ, ∀ (p : Hor r) (I : Fin (m + 2) → Index r),
    ‖alphaDeriv F m p I‖ ≤ C

/-- Theorem B, in the global horospherical chart used in §11. -/
def theoremB : Prop :=
  ∀ r : ℕ, 1 ≤ r → ∃ F : Hor r → Ambient r,
    ContDiff ℝ ∞ F ∧ isometric F ∧ boundedGeometry F

end IndependentB
