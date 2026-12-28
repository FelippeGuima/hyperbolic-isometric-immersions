import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped ContDiff InnerProductSpace

noncomputable section
namespace IndependentCorrection

abbrev Plane := ℝ × ℝ
abbrev Ambient := EuclideanSpace ℝ (Fin 4)
abbrev Map4 := Plane → Ambient
/-- Entries are tt, tx, xx, with no extra factor of two. -/
abbrev Tensor := Plane → Fin 3 → ℝ
abbrev Family := ℕ → ℕ → Map4
abbrev ComplexTensor := ℂ × ℂ → Fin 3 → ℂ

/-- Partial derivatives in the coordinate directions, including order zero. -/
def d {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a b : ℕ) (f : Plane → E) (p : Plane) : E :=
  iteratedFDeriv ℝ (a + b) f p (fun i => if i.val < a then (1, 0) else (0, 1))

def dc (a b : ℕ) (f : ComplexTensor) (z : ℂ × ℂ) : Fin 3 → ℂ :=
  iteratedFDeriv ℂ (a + b) f z (fun i => if i.val < a then (1, 0) else (0, 1))

def metric (f : Map4) : Tensor := fun p =>
  let t := d 1 0 f p
  let x := d 0 1 f p
  ![⟪t,t⟫_ℝ, ⟪t,x⟫_ℝ, ⟪x,x⟫_ℝ]

/-- Section 2, first variation of the metric. -/
def variation (f v : Map4) : Tensor := fun p =>
  let t := d 1 0 f p
  let x := d 0 1 f p
  let vt := d 1 0 v p
  let vx := d 0 1 v p
  ![2 * ⟪t,vt⟫_ℝ, ⟪t,vx⟫_ℝ + ⟪x,vt⟫_ℝ, 2 * ⟪x,vx⟫_ℝ]

/-- Multi-indices of the input tensor include zero. -/
abbrev Input (q : ℕ) :=
  {s : Fin (q + 1) × Fin (q + 1) // s.1.val + s.2.val ≤ q}

/-- The variables of the coefficient polynomials exclude order zero. -/
abbrev Variable (j : ℕ) :=
  {s : Fin (j + 1) × Fin (j + 1) // 1 ≤ s.1.val + s.2.val ∧ s.1.val + s.2.val ≤ j}
    × Fin 4

def jet (j : ℕ) (f : Map4) (p : Plane) (u : Variable j) : ℝ :=
  d u.1.val.1.val u.1.val.2.val f p u.2

/-- Preserve the specified polynomials without cancellation. -/
structure Operator (j q : ℕ) where
  numerator : Input q → Fin 4 → Fin 3 → MvPolynomial (Variable j) ℝ
  denominator : Input q → Fin 4 → Fin 3 → MvPolynomial (Variable j) ℝ

def Operator.apply {j q : ℕ} (R : Operator j q) (f : Map4) (h : Tensor) : Map4 :=
  fun p => WithLp.toLp 2 fun i =>
    ∑ s : Input q, ∑ k : Fin 3,
      MvPolynomial.eval (jet j f p) (R.numerator s i k) /
      MvPolynomial.eval (jet j f p) (R.denominator s i k) *
      d s.val.1.val s.val.2.val h p k

def Operator.isInverse {j q : ℕ} (R : Operator j q) : Prop :=
  ∀ (f : Map4) (h : Tensor) (p : Plane), ContDiffAt ℝ ∞ f p → ContDiffAt ℝ ∞ h p →
    (∀ s i k, MvPolynomial.eval (jet j f p) (R.denominator s i k) ≠ 0) →
    variation f (R.apply f h) p = h p

def weight (N : ℕ) (p : Plane) : ℝ := (N : ℝ) * (2 + Real.cosh p.1) ^ 8

def strip (w : ℝ) : Set (ℂ × ℂ) := {z | |z.1.im| < w ∧ |z.2.im| < w}

def extendsMetric (L₀ : ℕ) (N₀ : ℕ → ℕ) (g : Tensor) (c₀ : ℝ) : Prop :=
  ∃ (w : ℝ) (G : ComplexTensor), 0 < w ∧ DifferentiableOn ℂ G (strip w) ∧
    (∀ (p : Plane) (k : Fin 3), G (p.1, p.2) k = (g p k : ℂ)) ∧
    ∀ r : ℕ, ∃ C : ℝ, 0 < C ∧
      ∀ L ≥ L₀, ∀ N ≥ N₀ L, ∀ z ∈ strip w, ∀ a b : ℕ, a + b = r →
        ‖dc a b G z‖ ≤ C * weight N (z.1.re, z.2.re) ^ ((r : ℝ) + c₀)

def mapBounds (L₀ : ℕ) (N₀ : ℕ → ℕ) (F : Family) (c₀ : ℝ) : Prop :=
  ∀ L ≥ L₀, (∀ N ≥ N₀ L, ContDiff ℝ ∞ (F L N)) ∧
    ∀ r : ℕ, 1 ≤ r → ∃ C : ℝ, 0 < C ∧
      ∀ N ≥ N₀ L, ∀ p : Plane, ∀ a b : ℕ, a + b = r →
        ‖d a b (F L N) p‖ ≤ C * weight N p ^ ((r : ℝ) + c₀)

def defectBounds (L₀ : ℕ) (N₀ : ℕ → ℕ) (g : Tensor) (F : Family) : Prop :=
  ∀ (m : ℕ) (A : ℝ), 0 < A →
    ∃ L ≥ L₀, ∃ C : ℝ, 0 < C ∧ ∃ n ≥ N₀ L,
      ∀ N ≥ n, ∀ p : Plane, ∀ a b : ℕ, a + b ≤ m →
        ‖d a b (g - metric (F L N)) p‖ ≤ C * weight N p ^ (-A)

def denominatorBounds {j q : ℕ} (L₀ : ℕ) (N₀ : ℕ → ℕ) (F : Family)
    (R : Operator j q) (D : ℝ) : Prop :=
  ∀ L ≥ L₀, ∃ c : ℝ, 0 < c ∧ ∀ N ≥ N₀ L, ∀ (p : Plane) s i k,
    c * weight N p ^ (-D) ≤ |MvPolynomial.eval (jet j (F L N) p) (R.denominator s i k)|

def corrected (L₀ : ℕ) (N₀ : ℕ → ℕ) (g : Tensor) (F : Family) : Prop :=
  ∀ A₀ : ℝ, 0 < A₀ →
    ∃ L ≥ L₀, ∃ C : ℝ, 0 < C ∧ ∃ n ≥ N₀ L, ∀ N ≥ n,
      ∃ f : Map4, (∀ p, AnalyticAt ℝ f p) ∧ metric f = g ∧ ∀ p : Plane,
        ‖(f - F L N) p‖ + max ‖d 1 0 (f - F L N) p‖ ‖d 0 1 (f - F L N) p‖ ≤
          C * weight N p ^ (-A₀)

/-- Proposition 6.1. The exponents, orders and all polynomials are fixed before
choosing the approximation level. The frequency threshold can depend on it. -/
def proposition61 : Prop :=
  ∀ (g : Tensor) (F : Family) (L₀ : ℕ) (N₀ : ℕ → ℕ),
    (∀ L ≥ L₀, 2 ≤ N₀ L) →
    ∀ c₀ D : ℝ, 0 ≤ c₀ → 0 ≤ D →
    ∀ j q : ℕ, 1 ≤ j → ∀ R : Operator j q,
    extendsMetric L₀ N₀ g c₀ → mapBounds L₀ N₀ F c₀ → defectBounds L₀ N₀ g F →
    R.isInverse → denominatorBounds L₀ N₀ F R D →
    corrected L₀ N₀ g F

end IndependentCorrection
