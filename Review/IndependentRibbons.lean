import Mathlib

/-!
An independent statement of Sections 9–10. Coordinates on the cover are (u, θ)
and the order of ambient coordinates is (Re, Im, e₃, e₄). The Euclidean
metric is always the dot product, even though the ambient function type
uses the sup norm to define the (equivalent) topology of smoothness.
-/
set_option autoImplicit false
set_option relaxedAutoImplicit false
open Set Real
open scoped ContDiff

noncomputable section
namespace IndependentRibbons

abbrev Plane := ℝ × ℝ
abbrev Vec := Fin 4 → ℝ
abbrev Surface := Plane → Vec

def strip (L : ℝ) : Set Plane := Icc 0 L ×ˢ univ

def reflect (x : Vec) : Vec := ![x 0, -x 1, x 2, x 3]

def angularPeriod (I : Set ℝ) (F : Surface) : Prop :=
  ∀ u ∈ I, Function.Periodic (fun θ ↦ F (u, θ)) (2 * π)

def symmetry (I : Set ℝ) (F : Surface) : Prop :=
  ∀ u ∈ I, ∀ θ : ℝ, F (u, -θ) = reflect (F (u, θ))

def du (A : Set Plane) (F : Surface) (x : Plane) : Vec :=
  fderivWithin ℝ F A x (1, 0)

def dθ (A : Set Plane) (F : Surface) (x : Plane) : Vec :=
  fderivWithin ℝ F A x (0, 1)

/-- The mixed coefficient of the induced metric is zero. Injectivity is
explicit even for inputs whose positive metric coefficients follow from
other conditions in a statement. -/
def isometric (A : Set Plane) (F : Surface) (ρ w : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ ∞ F A ∧ ∀ x ∈ A,
    Function.Injective (fderivWithin ℝ F A x) ∧
    dotProduct (du A F x) (du A F x) = (ρ x.1)^2 ∧
    dotProduct (du A F x) (dθ A F x) = 0 ∧
    dotProduct (dθ A F x) (dθ A F x) = (w x.1)^2

def flat (A : Set Plane) (F : Surface) : Prop :=
  isometric A F (fun _ ↦ 1) (fun _ ↦ 1)

/-- Only used under the flat metric condition, which makes du,dθ an
orthonormal frame of the tangent plane. -/
def normalComponent (A : Set Plane) (F : Surface) (x : Plane) (v : Vec) : Vec :=
  v - dotProduct v (du A F x) • du A F x - dotProduct v (dθ A F x) • dθ A F x

/-- Diagonal independence plus the normalized relation with mixed entry
one. P specifies the condition on the determinant of the resulting S. -/
def normalConditions (A : Set Plane) (F : Surface) (P : ℝ → Prop) : Prop :=
  ∀ x ∈ A,
    let αuu := normalComponent A F x (du A (du A F) x)
    let αuθ := normalComponent A F x (du A (dθ A F) x)
    let αθθ := normalComponent A F x (dθ A (dθ A F) x)
    LinearIndependent ℝ ![αuu, αθθ] ∧
    ∃ a b : ℝ, a • αuu + (2 : ℝ) • αuθ + b • αθθ = 0 ∧ P (a * b - 1)

def e₃ : Vec := ![0, 0, 1, 0]
def e₄ : Vec := ![0, 0, 0, 1]

def ζ₁ (θ : ℝ) : Vec := ![cos θ, sin θ, 0, 0]
def ζ₃ (θ : ℝ) : Vec := ![-cos (3 * θ) / 3, sin (3 * θ) / 3, 0, 0]

def gamma (l θ : ℝ) : Vec :=
  cos l ^ 2 • ζ₁ θ + sin l ^ 2 • ζ₃ θ + (cos l * sin l * cos (2 * θ)) • e₃

def tangent (l : ℝ) : ℝ → Vec := deriv (gamma l)
def curvature (l t : ℝ) : ℝ :=
  sqrt (dotProduct (deriv (tangent l) t) (deriv (tangent l) t))
def principalNormal (l t : ℝ) : Vec :=
  (curvature l t)⁻¹ • deriv (tangent l) t

def cross3 (x y : Vec) : Vec :=
  ![x 1 * y 2 - x 2 * y 1, x 2 * y 0 - x 0 * y 2, x 0 * y 1 - x 1 * y 0, 0]

def binormal (l t : ℝ) : Vec := cross3 (tangent l t) (principalNormal l t)
def torsion (l t : ℝ) : ℝ := -dotProduct (deriv (binormal l) t) (principalNormal l t)
def pitch (l t : ℝ) : ℝ := torsion l t / curvature l t

def parameters : Set ℝ := Icc 0 (π / 2)

def goodWidth (v₀ : ℝ) : Prop :=
  0 < v₀ ∧ ∀ l ∈ parameters, ∀ v : ℝ, |v| < v₀ →
    ∀ t : ℝ, 0 < 1 + v * deriv (pitch l) t

def rulingAngle (l v t : ℝ) : ℝ := t + v * pitch l t
def η (l v : ℝ) : ℝ → ℝ := Function.invFun (rulingAngle l v)

def ribbon (l v θ : ℝ) : Vec :=
  let t := η l v θ
  gamma l t + v • (binormal l t + pitch l t • tangent l t)

def h (δ u : ℝ) : ℝ := δ * cos (u / δ)
def z (δ u : ℝ) : ℝ := δ * sin (u / δ)
def period (δ : ℝ) : ℝ := 2 * π * δ

def bent (δ l : ℝ) (x : Plane) : Vec :=
  ribbon l (h δ x.1) x.2 + z δ x.1 • e₄

/-- Preliminary claims of Section 9. In particular the choice of small
width really exists, and the inverse in the formula for η is a genuine
inverse on the real cover. These are proof obligations, not hypotheses
added to the lemma. -/
def ribbonPrerequisites : Prop :=
  (∀ l ∈ parameters,
    ContDiff ℝ ∞ (gamma l) ∧ ContDiff ℝ ∞ (binormal l) ∧ ContDiff ℝ ∞ (pitch l) ∧
    ∀ t : ℝ, dotProduct (tangent l t) (tangent l t) = 1 ∧ 1 ≤ curvature l t) ∧
  (∃ v₀, goodWidth v₀) ∧
  ∀ v₀, goodWidth v₀ → ∀ l ∈ parameters, ∀ v : ℝ, |v| < v₀ →
    Function.Bijective (rulingAngle l v)

/-- Lemma 9.1, including the radial periodicity specified immediately
before the statement of the lemma. -/
def lemma91 : Prop :=
  ∀ v₀, goodWidth v₀ → ∀ δ : ℝ, 0 < δ → δ < v₀ → ∀ l ∈ parameters,
    angularPeriod univ (bent δ l) ∧
    (∀ θ : ℝ, Function.Periodic (fun u ↦ bent δ l (u, θ)) (period δ)) ∧
    symmetry univ (bent δ l) ∧ flat univ (bent δ l) ∧
    normalConditions univ (bent δ l) (fun d ↦ d = -1)

def firstEnd (δ : ℝ) (x : Plane) : Vec :=
  ζ₁ x.2 + h δ x.1 • e₃ + z δ x.1 • e₄

def lastEnd (δ : ℝ) (x : Plane) : Vec :=
  ζ₃ x.2 + h δ x.1 • (-e₃) + z δ x.1 • e₄

/-- One common positive collar width suffices, by shrinking both
collars. The predicate includes both boundary circles. -/
def collars (L : ℝ) (left right : ℝ → Prop) : Prop :=
  ∃ r : ℝ, 0 < r ∧ r < L ∧
    (∀ u ∈ Icc 0 L, u < r → left u) ∧
    (∀ u ∈ Icc 0 L, L - r < u → right u)

def flatJoin (δ T : ℝ) (F : Surface) : Prop :=
  angularPeriod (Icc 0 T) F ∧ symmetry (Icc 0 T) F ∧
  flat (strip T) F ∧ normalConditions (strip T) F (fun d ↦ d ≠ 0) ∧
  collars T (fun u ↦ ∀ θ, F (u, θ) = firstEnd δ (u, θ))
    (fun u ↦ ∀ θ, F (u, θ) = lastEnd δ (u, θ))

/-- Lemma 10.1, with δ fixed after choosing v₀ as in Section 9. -/
def lemma101 : Prop :=
  ∀ v₀, goodWidth v₀ → ∀ δ : ℝ, 0 < δ → δ < v₀ →
    ∃ M : ℕ, 0 < M ∧ ∃ F : Surface, flatJoin δ ((M : ℝ) * period δ) F

def regularLoop (c : ℝ → Vec) : Prop :=
  ContDiff ℝ ∞ c ∧ Function.Periodic c (2 * π) ∧
    ∀ s : ℝ, dotProduct (deriv c s) (deriv c s) = 1 ∧ deriv (deriv c) s ≠ 0

def firstLoop (δ θ : ℝ) : Vec := ζ₁ θ + δ • e₃
def lastLoop (δ θ : ℝ) : Vec := ζ₃ θ - δ • e₃

/-- Remark 10.2 is the stated special case only. The prescribed values
hold for the same parameter s, without a boundary reparametrization. -/
def remark102 : Prop :=
  ∀ v₀, goodWidth v₀ → ∀ δ : ℝ, 0 < δ → δ < v₀ →
    regularLoop (firstLoop δ) ∧ regularLoop (lastLoop δ) ∧
    ∃ T : ℝ, 0 < T ∧ ∃ F : Surface,
      angularPeriod (Icc 0 T) F ∧ flat (strip T) F ∧
      ∀ s : ℝ, F (0, s) = firstLoop δ s ∧ F (T, s) = lastLoop δ s

/-- Basic C∞ neighborhood of 1 on a compact interval. The order is
finite but existential and unbounded. Pointwise strict estimates are
equivalent to strict estimates of the maxima by compactness. -/
def nearOne (U : ℝ) (N : ℕ) (ε : ℝ) (f : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ ∞ f (Icc 0 U) ∧
  ∀ j : ℕ, j ≤ N → ∀ u ∈ Icc 0 U,
    |iteratedDerivWithin j (fun t ↦ f t - 1) (Icc 0 U) u| < ε

def warpedEnd (U : ℝ) (F : Surface) (ρ w : ℝ → ℝ) (m : ℝ)
    (ζ : ℝ → Vec) (k : ℝ) (Z : ℝ → ℝ) (u : ℝ) : Prop :=
  HasDerivWithinAt Z (sqrt ((ρ u)^2 - (derivWithin w (Icc 0 U) u / m)^2)) (Icc 0 U) u ∧
  ∀ θ : ℝ, F (u, θ) = w u • ζ θ + k • e₃ + Z u • e₄

def warpedJoin (U : ℝ) (ρ w : ℝ → ℝ) (F : Surface) : Prop :=
  angularPeriod (Icc 0 U) F ∧ isometric (strip U) F ρ w ∧
  ∃ (k₁ k₃ : ℝ) (Z₁ Z₃ : ℝ → ℝ),
    collars U (warpedEnd U F ρ w 1 ζ₁ k₁ Z₁) (warpedEnd U F ρ w 3 ζ₃ k₃ Z₃)

/-- The bounds N ≥ 1, ε ≤ 1/2 can be imposed by shrinking. They force
w > 0 and |w'| < ρ. The order and radius are common to the two inputs
and are fixed before either input is chosen. -/
def warpedClaim (extra : ℝ → Surface → Prop) : Prop :=
  ∃ U : ℝ, 0 < U ∧ ∃ N : ℕ, 1 ≤ N ∧ ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 2 ∧
    ∀ ρ w : ℝ → ℝ, nearOne U N ε ρ → nearOne U N ε w →
      ∃ F : Surface, warpedJoin U ρ w F ∧ extra U F

/-- Proposition 10.3 as stated. -/
def proposition103 : Prop := warpedClaim (fun _ _ ↦ True)

/-- Additional conclusion obtained by the proof of Proposition 10.3. -/
def proposition103Equivariant : Prop := warpedClaim (fun U ↦ symmetry (Icc 0 U))

end IndependentRibbons
