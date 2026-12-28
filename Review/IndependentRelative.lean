import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section
open Set Filter Topology
open scoped ContDiff

namespace IndependentRelative

abbrev Plane := ℝ × ℝ
abbrev Ambient := Fin 4 → ℝ
abbrev Tensor := Fin 2 → Fin 2 → ℝ

def strip (a b : ℝ) : Set Plane := {p | p.1 ∈ Icc a b}

/-- Lifts of maps on the closed annulus. Off the strip no constraint is imposed. -/
def smoothCylinder {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (a b : ℝ) (f : Plane → Y) : Prop :=
  ContDiffOn ℝ ∞ f (strip a b) ∧
    ∀ p ∈ strip a b, f (p.1, p.2 + 2 * Real.pi) = f p

def reflect (p : Plane) : Plane := (p.1, -p.2)

def conjugate (w : Ambient) : Ambient := fun i => if i = 1 then -(w i) else w i

def equivariant (a b : ℝ) (f : Plane → Ambient) : Prop :=
  ∀ p ∈ strip a b, f (reflect p) = conjugate (f p)

def axis (i : Fin 2) : Plane := if i = 0 then (1,0) else (0,1)

def sign (i : Fin 2) : ℝ := if i = 0 then 1 else -1

def invariantSymmetric (a b : ℝ) (D : Plane → Tensor) : Prop :=
  ∀ p ∈ strip a b, ∀ i j, D p i j = D p j i ∧
    D (reflect p) i j = sign i * sign j * D p i j

/-- The order-zero condition is included via the empty multilinear argument. -/
def flat {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (a b : ℝ) (f : Plane → Y) : Prop :=
  ∀ u : ℝ, u = a ∨ u = b → ∀ θ : ℝ, ∀ n : ℕ,
    iteratedFDerivWithin ℝ n f (strip a b) (u,θ) = 0

def immersion (a b : ℝ) (J : Plane → Ambient) : Prop :=
  ∀ p ∈ strip a b, Function.Injective (fderivWithin ℝ J (strip a b) p)

def metric (a b : ℝ) (J : Plane → Ambient) (p : Plane) : Tensor :=
  let L := fderivWithin ℝ J (strip a b) p
  fun i j => dotProduct (L (axis i)) (L (axis j))

/-- Characterization of w as the normal part of z, using the Euclidean
dot product even though the ambient function type carries a sup norm. -/
def normalPart (J : Plane → Ambient) (s : Set Plane) (p : Plane) (z w : Ambient) : Prop :=
  let L := fderivWithin ℝ J s p
  (∃ h : Plane, z = L h + w) ∧ ∀ h : Plane, dotProduct w (L h) = 0

def regular (a b : ℝ) (J : Plane → Ambient) : Prop :=
  ∀ p ∈ strip a b,
    let H := iteratedFDerivWithin ℝ 2 J (strip a b) p
    ∃ A B C : Ambient,
      normalPart J (strip a b) p (H ![axis 0, axis 0]) A ∧
      normalPart J (strip a b) p (H ![axis 0, axis 1]) B ∧
      normalPart J (strip a b) p (H ![axis 1, axis 1]) C ∧
      (∀ x y : ℝ, x • A + y • C = 0 → x = 0 ∧ y = 0) ∧
      ∃ s t : ℝ, s • A + (2 : ℝ) • B + t • C = 0 ∧ s * t - 1 ≠ 0

/-- Basic C^∞ neighborhoods on a compact annulus use finitely many
derivatives. All angles give the same bounds as a full period. -/
def near {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (a b : ℝ) (k : ℕ) (ε : ℝ) (f g : Plane → Y) : Prop :=
  ∀ n ≤ k, ∀ p ∈ strip a b,
    ‖iteratedFDerivWithin ℝ n f (strip a b) p -
     iteratedFDerivWithin ℝ n g (strip a b) p‖ < ε

/-- Lemma 8.3. The neighborhood is chosen after Z and before (J,D). -/
def relativeAnnulus : Prop :=
  ∀ a b : ℝ, a < b → ∀ Z : Plane → Ambient,
    smoothCylinder a b Z → equivariant a b Z → immersion a b Z → regular a b Z →
    ∃ k : ℕ, ∃ ε : ℝ, 0 < ε ∧
      ∀ (J : Plane → Ambient) (D : Plane → Tensor),
        smoothCylinder a b J → equivariant a b J → immersion a b J →
        smoothCylinder a b D → invariantSymmetric a b D → flat a b D →
        near a b k ε J Z → near a b k ε D 0 →
        ∃ V : Plane → Ambient, smoothCylinder a b V ∧ equivariant a b V ∧ flat a b V ∧
          (∀ p ∈ strip a b, metric a b (J + V) p = metric a b J p + D p) ∧
          immersion a b (J + V) ∧ regular a b (J + V)

/-- The double carries the radial period twice the annulus width. -/
def smoothDouble (a b : ℝ) (f : Plane → ℝ) : Prop :=
  ContDiff ℝ ∞ f ∧ (∀ p : Plane, f (p.1 + 2 * (b - a), p.2) = f p) ∧
    ∀ p : Plane, f (p.1, p.2 + 2 * Real.pi) = f p

/-- Upper bounds avoid conventions about the supremum of an unbounded set. -/
def boundedOrder (s : Set Plane) (f : Plane → ℝ) (k : ℕ) (M : ℝ) : Prop :=
  ∀ n ≤ k, ∀ p ∈ s, ‖iteratedFDerivWithin ℝ n f s p‖ ≤ M

/-- Theorem 8.2. The operator on representatives descends to the annulus.
There is just one operator for all derivative orders. -/
def extension : Prop :=
  ∀ a b : ℝ, a < b → ∃ E : (Plane → ℝ) → (Plane → ℝ),
    (∀ f, smoothCylinder a b f → smoothDouble a b (E f) ∧ EqOn (E f) f (strip a b)) ∧
    (∀ f g, smoothCylinder a b f → smoothCylinder a b g →
      EqOn f g (strip a b) → E f = E g) ∧
    (∀ f g, smoothCylinder a b f → smoothCylinder a b g →
      ∀ c : ℝ, E (c • f + g) = c • E f + E g) ∧
    ∀ k : ℕ, ∃ c : ℝ, 0 < c ∧ ∀ f, smoothCylinder a b f →
      ∀ M : ℝ, 0 ≤ M → boundedOrder (strip a b) f k M → boundedOrder univ (E f) k (c*M)

end IndependentRelative

namespace IndependentRelative.Hamilton

universe u v w z

/-- Hamilton's sequence space Σ(B), as a predicate on sequences in B. -/
def fast {B : Type w} [NormedAddCommGroup B] (x : ℕ → B) : Prop :=
  ∀ n : ℕ, Summable (fun i : ℕ => Real.exp ((n : ℝ) * i) * ‖x i‖)

/-- Used only with summable series, guaranteed by fast. -/
def weight {B : Type w} [NormedAddCommGroup B] (n : ℕ) (x : ℕ → B) : ℝ :=
  ∑' i : ℕ, Real.exp ((n : ℝ) * i) * ‖x i‖

/-- The grading defines the topology. Completeness uses the additive uniformity.
The retraction is required to be linear and controlled only on Σ(B). -/
def tameSpace {E : Type u} [AddCommGroup E] [Module ℝ E] [UniformSpace E]
    (p : ℕ → Seminorm ℝ E) : Prop :=
  T2Space E ∧ IsUniformAddGroup E ∧ CompleteSpace E ∧ ContinuousSMul ℝ E ∧
  WithSeminorms p ∧ (∀ x : E, Monotone (fun n => p n x)) ∧
  ∃ (B : Type w) (_ : NormedAddCommGroup B) (_ : NormedSpace ℝ B) (_ : CompleteSpace B)
    (i : E →ₗ[ℝ] (ℕ → B)) (r : (ℕ → B) → E),
    (∀ x, fast (i x)) ∧ Function.LeftInverse r i ∧
    (∀ x y, fast x → fast y → ∀ c : ℝ, r (c • x + y) = c • r x + r y) ∧
    (∃ d b : ℕ, ∀ n ≥ b, ∃ C : ℝ, 0 < C ∧
      ∀ x, weight n (i x) ≤ C * p (n + d) x) ∧
    (∃ d b : ℕ, ∀ n ≥ b, ∃ C : ℝ, 0 < C ∧
      ∀ x, fast x → p n (r x) ≤ C * weight (n + d) x)

/-- A tame estimate is local in the joint variables. The degree and base
are chosen once on each neighborhood. Constants can depend on n. -/
def tameOn {E : Type u} {F : Type v} [TopologicalSpace E] [TopologicalSpace F]
    (p : ℕ → E → ℝ) (q : ℕ → F → ℝ) (U : Set E) (f : E → F) : Prop :=
  ContinuousOn f U ∧ ∀ x ∈ U,
    ∃ V ∈ 𝓝 x, V ⊆ U ∧ ∃ d b : ℕ, ∀ n ≥ b,
      ∃ C : ℝ, 0 < C ∧ ∀ y ∈ V, q n (f y) ≤ C * (1 + p (n + d) y)

/-- Hamilton's base-point derivative, evaluated in the fixed direction h. -/
def hasVariation {E : Type u} {F : Type v}
    [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
    (f : E → F) (x h : E) (w : F) : Prop :=
  Tendsto (fun t : ℝ => t⁻¹ • (f (x + t • h) - f x)) (𝓝[≠] 0) (𝓝 w)

/-- All iterated directional derivatives are continuous and tame jointly in
the point and all directions, with the sum grading on finite products. -/
def smoothTameOn {E : Type u} {F : Type v}
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
    (p : ℕ → E → ℝ) (q : ℕ → F → ℝ) (U : Set E) (f : E → F) : Prop :=
  IsOpen U ∧
  ∃ D : (m : ℕ) → E → (Fin m → E) → F,
    (∀ x ∈ U, ∀ v, D 0 x v = f x) ∧
    (∀ m, ∀ x ∈ U, ∀ (v : Fin m → E) (h : E),
      hasVariation (fun y => D m y v) x h (D (m + 1) x (Fin.cons h v))) ∧
    ∀ m : ℕ,
      tameOn (fun n z => p n z.1 + ∑ j : Fin m, p n (z.2 j)) q
        (U ×ˢ (univ : Set (Fin m → E))) (Function.uncurry (D m))

/-- Theorem 8.1. Every neighborhood of p in U has image containing a
neighborhood of Φ p. Only the right inverse of the differential is assumed. -/
def metricSubmersion : Prop :=
  ∀ (E : Type u) [AddCommGroup E] [Module ℝ E] [UniformSpace E]
    (F : Type v) [AddCommGroup F] [Module ℝ F] [UniformSpace F]
    (e : ℕ → Seminorm ℝ E) (f : ℕ → Seminorm ℝ F),
    tameSpace.{u,w} e → tameSpace.{v,z} f →
    ∀ (U : Set E) (Φ : E → F) (p : E), IsOpen U → p ∈ U →
    smoothTameOn (fun n x => e n x) (fun n y => f n y) U Φ →
    (∃ (W : Set E) (R : E × F → E), IsOpen W ∧ p ∈ W ∧ W ⊆ U ∧
      smoothTameOn (fun n t => e n t.1 + f n t.2) (fun n x => e n x) (W ×ˢ univ) R ∧
      ∀ q ∈ W, IsLinearMap ℝ (fun d => R (q,d)) ∧ ∀ d, hasVariation Φ q (R (q,d)) d) →
    ∀ V ∈ 𝓝 p, Φ '' (V ∩ U) ∈ 𝓝 (Φ p)

end IndependentRelative.Hamilton
