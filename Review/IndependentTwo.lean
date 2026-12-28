import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section
open scoped ContDiff InnerProductSpace BigOperators Matrix

namespace IndependentTwo

abbrev I := Fin 2
abbrev Domain := EuclideanSpace ℝ I
abbrev Ambient := EuclideanSpace ℝ (Fin 4)
abbrev Field := Domain → Ambient
abbrev Mat := Matrix I I ℝ
abbrev Metric := Domain → Mat
abbrev OneForm := Domain → I → ℝ

/-- Local regularity of an immersed chart. Only the germ at p enters the formulas. -/
def Immersed (F : Field) (p : Domain) : Prop :=
  ContDiffAt ℝ ∞ F p ∧ Function.Injective (fderiv ℝ F p)

def Frame (i : I) : Domain := EuclideanSpace.single i 1

def pd {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (i : I) (f : Domain → E) (p : Domain) : E :=
  fderiv ℝ f p (Frame i)

def metric (F : Field) : Metric :=
  fun p => Matrix.of fun i j => ⟪pd i F p, pd j F p⟫_ℝ

def Riemannian (g : Metric) (p : Domain) : Prop :=
  (∀ i j : I, ContDiffAt ℝ ∞ (fun x => g x i j) p) ∧ (g p).PosDef

/-- Applied in a chart U, with F immersed and g Riemannian at every point of U. -/
def ShortOn (U : Set Domain) (F : Field) (g : Metric) : Prop :=
  ∀ p ∈ U, (g p - metric F p).PosSemidef

def GramRegularity : Prop :=
  ∀ (F : Field) (p : Domain), Immersed F p →
    (metric F p).PosDef ∧ 0 < (metric F p).det

def tangent (F : Field) (p : Domain) : Submodule ℝ Ambient :=
  LinearMap.range (fderiv ℝ F p).toLinearMap

def normal (F : Field) (p : Domain) : Submodule ℝ Ambient :=
  (tangent F p).orthogonal

def alpha (F : Field) (p : Domain) (i j : I) : Ambient :=
  (normal F p).starProjection (pd i (pd j F) p)

def variation (F V : Field) (p : Domain) : Mat :=
  Matrix.of fun i j => deriv (fun t : ℝ => metric (F + t • V) p i j) 0

def FirstVariation : Prop :=
  ∀ (F V : Field) (p : Domain), Immersed F p → ContDiffAt ℝ ∞ V p →
    ∀ i j : I, HasDerivAt (fun t : ℝ => metric (F + t • V) p i j)
      (⟪pd i F p, pd j V p⟫_ℝ + ⟪pd j F p, pd i V p⟫_ℝ) 0

def QuadraticError : Prop :=
  ∀ (F V : Field) (g : Metric) (p : Domain), Immersed F p → ContDiffAt ℝ ∞ V p →
    Riemannian g p → variation F V p = g p - metric F p →
      g p - metric (F + V) p = -metric V p

def omega (F V : Field) : OneForm :=
  fun p i => ⟪V p, pd i F p⟫_ℝ

def raiseIndex (g : Metric) (w : OneForm) (p : Domain) : Domain :=
  ∑ i : I, (∑ j : I, (g p)⁻¹ i j * w p j) • Frame i

def TangentialRecovery : Prop :=
  ∀ (F V : Field) (p : Domain), Immersed F p →
    let Z := raiseIndex (metric F) (omega F V) p
    let ν := (normal F p).starProjection (V p)
    V p = fderiv ℝ F p Z + ν ∧
    (∀ i : I, omega F V p i = ∑ j : I, metric F p i j * Z j) ∧
    (tangent F p).starProjection (V p) =
      ∑ i : I, ∑ j : I, ((metric F p)⁻¹ i j * omega F V p j) • pd i F p

/-- Γ^k_{ij} of the Levi-Civita connection, computed from the metric alone. -/
def gamma (g : Metric) (p : Domain) (k i j : I) : ℝ :=
  (1 / 2 : ℝ) * ∑ l : I, (g p)⁻¹ k l *
    (pd i (fun x => g x j l) p + pd j (fun x => g x i l) p - pd l (fun x => g x i j) p)

def nabla (g : Metric) (w : OneForm) (p : Domain) (i j : I) : ℝ :=
  pd i (fun x => w x j) p - ∑ k : I, gamma g p k i j * w p k

def GaussFormula : Prop :=
  ∀ (F : Field) (p : Domain), Immersed F p → ∀ i j : I,
    pd i (pd j F) p =
      (∑ k : I, gamma (metric F) p k i j • pd k F p) + alpha F p i j

def NormalMetricVariation : Prop :=
  ∀ (F V : Field) (p : Domain), Immersed F p → ContDiffAt ℝ ∞ V p →
    let D := nabla (metric F) (omega F V) p
    let ν := (normal F p).starProjection (V p)
    ∀ i j : I, variation F V p i j =
      D i j + D j i - 2 * ⟪alpha F p i j, ν⟫_ℝ

/-- Symmetric two-tensors are triples of real components (00, 01, 11). -/
abbrev Sym := Fin 3 → ℝ

def symMat (b : Sym) : Mat := !![b 0, b 1; b 1, b 2]

def normalComponent (F : Field) (p : Domain) (i j : I) : normal F p →ₗ[ℝ] ℝ :=
  (-2 : ℝ) • ((innerₗ Ambient (alpha F p i j)).comp (normal F p).subtype)

def B (F : Field) (p : Domain) : normal F p →ₗ[ℝ] Sym :=
  LinearMap.pi ![normalComponent F p 0 0, normalComponent F p 0 1, normalComponent F p 1 1]

def firstNormal (F : Field) (p : Domain) : Submodule ℝ Ambient :=
  Submodule.span ℝ {alpha F p 0 0, alpha F p 0 1, alpha F p 1 1}

def NormalRank : Prop :=
  ∀ (F : Field) (p : Domain), Immersed F p →
    Module.finrank ℝ (normal F p) = 2 ∧
    Module.finrank ℝ (LinearMap.range (B F p)) = Module.finrank ℝ (firstNormal F p) ∧
    Module.finrank ℝ (LinearMap.range (B F p)) ≤ 2

def Relation (F : Field) (p : Domain) (Q : Sym) : Prop :=
  Q 0 • alpha F p 0 0 + (2 * Q 1) • alpha F p 0 1 + Q 2 • alpha F p 1 1 = 0

def UniqueRelation : Prop :=
  ∀ (F : Field) (p : Domain), Immersed F p → firstNormal F p = normal F p →
    ∃ Q : Sym, Q ≠ 0 ∧ Relation F p Q ∧
      ∀ Q' : Sym, Q' ≠ 0 → Relation F p Q' → ∃ c : ℝ, c ≠ 0 ∧ Q' = c • Q

def contract (Q : Sym) : Sym →ₗ[ℝ] ℝ :=
  Q 0 • LinearMap.proj 0 + (2 * Q 1) • LinearMap.proj 1 + Q 2 • LinearMap.proj 2

def Compatible (F : Field) (p : Domain) (Q h : Sym) (w : OneForm) : Prop :=
  (∑ i : I, ∑ j : I, symMat Q i j * nabla (metric F) w p i j) =
    (1 / 2 : ℝ) * contract Q h

def CompatibilityNecessary : Prop :=
  ∀ (F V : Field) (p : Domain) (Q h : Sym), Immersed F p → ContDiffAt ℝ ∞ V p →
    Relation F p Q → variation F V p = symMat h → Compatible F p Q h (omega F V)

def residual (F : Field) (p : Domain) (h : Sym) (w : OneForm) : Sym :=
  let D := nabla (metric F) w p
  ![h 0 - D 0 0 - D 0 0, h 1 - D 0 1 - D 1 0, h 2 - D 1 1 - D 1 1]

def ImageEqualsKernel : Prop :=
  ∀ (F : Field) (p : Domain) (Q : Sym), Immersed F p → firstNormal F p = normal F p →
    Q ≠ 0 → Relation F p Q →
      LinearMap.range (B F p) = LinearMap.ker (contract Q) ∧
      Module.finrank ℝ (LinearMap.ker (contract Q)) = 2

def CompatibilityCriterion : Prop :=
  ∀ (F : Field) (p : Domain) (Q h : Sym) (w : OneForm),
    Immersed F p → firstNormal F p = normal F p → Q ≠ 0 → Relation F p Q →
    ContDiffAt ℝ ∞ w p →
      (Compatible F p Q h w ↔ ∃! ν : normal F p, B F p ν = residual F p h w)

def curvatureComponent (g : Metric) (p : Domain) (k : I) : ℝ :=
  pd 0 (fun x => gamma g x k 1 1) p - pd 1 (fun x => gamma g x k 0 1) p +
    ∑ l : I, (gamma g p l 1 1 * gamma g p k 0 l - gamma g p l 0 1 * gamma g p k 1 l)

def gaussianCurvature (g : Metric) (p : Domain) : ℝ :=
  (∑ k : I, g p k 0 * curvatureComponent g p k) / (g p).det

def GaussEquation : Prop :=
  ∀ (F : Field) (p : Domain), Immersed F p →
    gaussianCurvature (metric F) p * (metric F p).det =
      ⟪alpha F p 0 0, alpha F p 1 1⟫_ℝ - ‖alpha F p 0 1‖ ^ 2

end IndependentTwo
