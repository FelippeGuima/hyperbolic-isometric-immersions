import Mathlib

/-!
Independent statement draft, v9i, Section 8.
The three targets are propositions. No result is assumed.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Filter Topology Set
open scoped ContDiff InnerProductSpace

noncomputable section

namespace IndependentEight

namespace Hamilton

universe u v

/-- Hamilton's space Σ(B) of exponentially decreasing sequences, using
the weighted ℓ¹ grading. In particular every sum in the grading converges. -/
def rapidSequences (B : Type u) [NormedAddCommGroup B] [NormedSpace ℝ B] :
    Submodule ℝ (ℕ → B) where
  carrier := {x | ∀ n : ℕ, Summable (fun k : ℕ => Real.exp (n * (k : ℝ)) * ‖x k‖)}
  zero_mem' := by
    intro n
    simpa using (summable_zero (β := ℕ) (α := ℝ))
  add_mem' := by
    intro x y hx hy n
    apply Summable.of_nonneg_of_le _ _ ((hx n).add (hy n))
    · intro k
      exact mul_nonneg (Real.exp_pos _).le (norm_nonneg _)
    · intro k
      rw [Pi.add_apply, ← mul_add]
      exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (Real.exp_pos _).le
  smul_mem' := by
    intro c x hx n
    convert (hx n).mul_left ‖c‖ using 1
    funext k
    rw [Pi.smul_apply, norm_smul, mul_left_comm]

def rapidGrade {B : Type u} [NormedAddCommGroup B] [NormedSpace ℝ B]
    (n : ℕ) (x : rapidSequences B) : ℝ :=
  ∑' k : ℕ, Real.exp (n * (k : ℝ)) * ‖x.val k‖

/-- Linear tame bound with fixed loss r and base b. -/
def linearBound {E : Type u} {F : Type v}
    (p : ℕ → E → ℝ) (q : ℕ → F → ℝ) (f : E → F) : Prop :=
  ∃ r b : ℕ, ∀ n ≥ b, ∃ C : ℝ, 0 < C ∧ ∀ x, q n (f x) ≤ C * p (n + r) x

/-- Used on separated, complete uniform additive groups. The monotone
countable family of seminorms generates the topology and E is a tame
linear retract of Σ(B) for a Banach space B. -/
def tameFrechet {E : Type u} [AddCommGroup E] [Module ℝ E] [UniformSpace E]
    (p : ℕ → Seminorm ℝ E) : Prop :=
  WithSeminorms p ∧ Monotone p ∧
  ∃ (B : Type u) (_ : NormedAddCommGroup B) (_ : NormedSpace ℝ B) (_ : CompleteSpace B)
    (i : E →ₗ[ℝ] rapidSequences B) (j : rapidSequences B →ₗ[ℝ] E),
      Function.LeftInverse j i ∧
      linearBound (fun n => p n) rapidGrade i ∧
      linearBound rapidGrade (fun n => p n) j

section Calculus

variable {E : Type u} {F : Type v} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] [TopologicalSpace E] [TopologicalSpace F]

/-- Directional derivative in a topological vector space. -/
def hasVariation (f : E → F) (x h : E) (y : F) : Prop :=
  Tendsto (fun t : ℝ => t⁻¹ • (f (x + t • h) - f x)) (𝓝[≠] 0) (𝓝 y)

/-- Local nonlinear tame bounds. The loss and base are uniform on a
neighborhood, while the constant may depend on the order. -/
def tameOn (p : ℕ → E → ℝ) (q : ℕ → F → ℝ) (U : Set E) (f : E → F) : Prop :=
  ∀ x ∈ U, ∃ W ∈ 𝓝 x, W ⊆ U ∧
    ∃ r b : ℕ, ∀ n ≥ b, ∃ C : ℝ, 0 < C ∧ ∀ y ∈ W, q n (f y) ≤ C * (1 + p (n + r) y)

/-- All iterated directional derivatives exist, are jointly continuous
and are tame as functions of the point and all the directions. -/
def smoothTameOn (p : ℕ → E → ℝ) (q : ℕ → F → ℝ) (U : Set E) (f : E → F) : Prop :=
  ∃ D : (n : ℕ) → E × (Fin n → E) → F,
    (∀ x ∈ U, ∀ v, D 0 (x,v) = f x) ∧
    (∀ (n : ℕ) (x : E), x ∈ U → ∀ v : Fin (n+1) → E,
      hasVariation (fun z => D n (z, fun i => v i.succ)) x (v 0) (D (n+1) (x,v))) ∧
    ∀ n : ℕ, ContinuousOn (D n) {z | z.1 ∈ U} ∧
      tameOn (fun k (z : E × (Fin n → E)) => p k z.1 + ∑ i, p k (z.2 i))
        q {z | z.1 ∈ U} (D n)

/-- A single neighborhood on which the inverse varies smoothly and tamely,
with a linear map at every base point and arbitrary direction d. -/
def localRightInverse (p : ℕ → E → ℝ) (q : ℕ → F → ℝ)
    (U : Set E) (Φ : E → F) (x : E) : Prop :=
  ∃ W : Set E, IsOpen W ∧ x ∈ W ∧ W ⊆ U ∧ ∃ R : E → F →ₗ[ℝ] E,
    smoothTameOn (fun k (z : E × F) => p k z.1 + q k z.2)
      p {z | z.1 ∈ W} (fun z => R z.1 z.2) ∧
    ∀ y ∈ W, ∀ d, hasVariation Φ y (R y d) d

end Calculus

/-- 8.1, Hamilton's submersion theorem. Local surjectivity is stated for
each neighborhood of x in U, by taking its intersection with U. -/
def theorem81 : Prop :=
  ∀ (E : Type u) (F : Type v)
    [AddCommGroup E] [Module ℝ E] [UniformSpace E] [IsUniformAddGroup E]
    [ContinuousSMul ℝ E] [T2Space E] [CompleteSpace E]
    [AddCommGroup F] [Module ℝ F] [UniformSpace F] [IsUniformAddGroup F]
    [ContinuousSMul ℝ F] [T2Space F] [CompleteSpace F]
    (p : ℕ → Seminorm ℝ E) (q : ℕ → Seminorm ℝ F),
    tameFrechet p → tameFrechet q →
    ∀ (U : Set E) (Φ : E → F) (x : E), IsOpen U → x ∈ U →
      smoothTameOn (fun n => p n) (fun n => q n) U Φ →
      localRightInverse (fun n => p n) (fun n => q n) U Φ x →
      ∀ W ∈ 𝓝 x, Φ '' (W ∩ U) ∈ 𝓝 (Φ x)

end Hamilton

namespace Annulus

abbrev Plane := ℝ × ℝ
abbrev Ambient := EuclideanSpace ℝ (Fin 4)
abbrev Tensor := Fin 2 → Fin 2 → ℝ

/-- Universal cover of the annulus. Ambient representatives have
unconstrained values off this closed strip. -/
def strip (a b : ℝ) : Set Plane := {p | p.1 ∈ Icc a b}

variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]

def smoothPeriodic (a b : ℝ) (f : Plane → B) : Prop :=
  ContDiffOn ℝ ∞ f (strip a b) ∧
  ∀ p ∈ strip a b, f (p.1, p.2 + 2 * Real.pi) = f p

/-- The non-strict Cᵏ bound written pointwise. Order zero is included.
Taking all possible bounds represents the sup norm without partial suprema. -/
def boundedJets (s : Set Plane) (f : Plane → B) (k : ℕ) (M : ℝ) : Prop :=
  ∀ n ≤ k, ∀ p ∈ s, ‖iteratedFDerivWithin ℝ n f s p‖ ≤ M

/-- Smooth scalar lifts from A, as a linear domain for the extension. -/
def representatives (a b : ℝ) : Submodule ℝ (Plane → ℝ) where
  carrier := {f | smoothPeriodic a b f}
  zero_mem' := ⟨contDiffOn_const, fun _ _ => rfl⟩
  add_mem' := by
    intro f g hf hg
    refine ⟨hf.1.add hg.1, ?_⟩
    intro p hp
    simp only [Pi.add_apply, hf.2 p hp, hg.2 p hp]
  smul_mem' := by
    intro c f hf
    refine ⟨hf.1.const_smul c, ?_⟩
    intro p hp
    simp only [Pi.smul_apply, hf.2 p hp]

/-- Smooth scalar functions on the double, presented as functions on
the plane of periods (2(b-a),0) and (0,2π). -/
def onDouble (a b : ℝ) (g : Plane → ℝ) : Prop :=
  ContDiff ℝ ∞ g ∧ Function.Periodic g (2 * (b - a), 0) ∧
    Function.Periodic g (0, 2 * Real.pi)

/-- 8.2, Seeley's extension theorem. E descends through equality on the
strip and restricts to the identity there. The same E works for all k,
and each C works for all smooth f. -/
def theorem82 : Prop :=
  ∀ a b : ℝ, a < b →
    ∃ E : representatives a b →ₗ[ℝ] (Plane → ℝ),
      (∀ f g, EqOn f.val g.val (strip a b) → E f = E g) ∧
      (∀ f, onDouble a b (E f) ∧ EqOn (E f) f.val (strip a b)) ∧
      ∀ k : ℕ, ∃ C : ℝ, 0 < C ∧
        ∀ f, ∀ M : ℝ, 0 ≤ M → boundedJets (strip a b) f.val k M →
          boundedJets univ (E f) k (C * M)

/-- Vanishing of all relative jets on both boundary lines, including
the order-zero jet. Called only for smooth periodic data. -/
def flat (a b : ℝ) (f : Plane → B) : Prop :=
  ∀ n : ℕ, ∀ p : Plane, p.1 = a ∨ p.1 = b →
    iteratedFDerivWithin ℝ n f (strip a b) p = 0

def reflect (p : Plane) : Plane := (p.1, -p.2)

/-- Coordinates 0 and 1 give the real and imaginary parts, respectively. -/
def conjugate (x : Ambient) : Ambient :=
  WithLp.toLp 2 (fun i => if i = 1 then -x i else x i)

def equivariant (a b : ℝ) (J : Plane → Ambient) : Prop :=
  ∀ p ∈ strip a b, J (reflect p) = conjugate (J p)

/-- Symmetry in the indices is separate from reflection invariance.
Pullback introduces a minus sign precisely on the mixed components. -/
def admissibleTensor (a b : ℝ) (D : Plane → Tensor) : Prop :=
  smoothPeriodic a b D ∧ flat a b D ∧
  ∀ p ∈ strip a b, ∀ i j, D p i j = D p j i ∧
    D (reflect p) i j = if i = j then D p i j else -D p i j

def immersion (a b : ℝ) (J : Plane → Ambient) : Prop :=
  smoothPeriodic a b J ∧
  ∀ p ∈ strip a b, Function.Injective (fderivWithin ℝ J (strip a b) p)

def basis : Fin 2 → Plane := ![(1,0), (0,1)]

def metric (a b : ℝ) (J : Plane → Ambient) (p : Plane) : Tensor :=
  let d := fderivWithin ℝ J (strip a b) p
  fun i j => ⟪d (basis i), d (basis j)⟫_ℝ

/-- Orthogonal projection of the ambient Hessian to the normal space. -/
def alpha (a b : ℝ) (J : Plane → Ambient) (p : Plane) (i j : Fin 2) : Ambient :=
  let tangent := LinearMap.range (fderivWithin ℝ J (strip a b) p)
  tangent.orthogonal.starProjection
    (iteratedFDerivWithin ℝ 2 J (strip a b) p ![basis i, basis j])

/-- S has rows (r,1) and (1,t). The independence clause forces uniqueness
of r and t, so a pointwise determinant test suffices. -/
def nondegenerate (a b : ℝ) (J : Plane → Ambient) : Prop :=
  ∀ p ∈ strip a b,
    let A := alpha a b J p
    LinearIndependent ℝ ![A 0 0, A 1 1] ∧
      ∃ r t : ℝ, r • A 0 0 + (2 : ℝ) • A 0 1 + t • A 1 1 = 0 ∧ r * t - 1 ≠ 0

/-- 8.3, relative metric correction. A C∞ neighborhood of (Z,0) on
a compact annulus contains a common finite-order Cᵏ ball of positive
radius. Closed balls of smaller positive radii work equally well. -/
def lemma83 : Prop :=
  ∀ a b : ℝ, a < b → ∀ Z : Plane → Ambient,
    immersion a b Z → equivariant a b Z → nondegenerate a b Z →
    ∃ k : ℕ, ∃ ε : ℝ, 0 < ε ∧
      ∀ (J : Plane → Ambient) (D : Plane → Tensor),
        immersion a b J → equivariant a b J → admissibleTensor a b D →
        boundedJets (strip a b) (J - Z) k ε → boundedJets (strip a b) D k ε →
        ∃ V : Plane → Ambient,
          smoothPeriodic a b V ∧ equivariant a b V ∧ flat a b V ∧
          EqOn (metric a b (J + V)) (metric a b J + D) (strip a b) ∧
          immersion a b (J + V) ∧ nondegenerate a b (J + V)

end Annulus
end IndependentEight
