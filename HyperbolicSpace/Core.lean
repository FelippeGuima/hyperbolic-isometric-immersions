import HyperbolicSpace.Transition

/-! The rescaled annulus before straightening the two outer collars. -/
noncomputable section
open Set Filter
open scoped ContDiff Topology

namespace HyperbolicSpace.Blocks
open HyperbolicSpace.Annulus

def speed (B ε : ℝ) (k : ℕ) (u : ℝ) : ℝ :=
  Real.sqrt (1 - (B + ((1:ℝ)/3^k)^2) * ε^2 * Real.exp (2*ε*u))

def circular (ε : ℝ) (k : ℕ) (H Z : ℝ → ℝ) (p : Plane) : Vec :=
  ![(-1:ℝ)^k * (1/3^k) * Real.exp (ε*p.1) * Real.cos (3^k*p.2),
    (1/3^k) * Real.exp (ε*p.1) * Real.sin (3^k*p.2), H p.1, Z p.1]

def CoreEnd (B ε δ u : ℝ) (k : ℕ) (G : Surface) : Prop :=
  ∃ H Z : ℝ → ℝ, ∀ᶠ v in 𝓝 u,
    (∀ θ, G (v,θ) = circular ε k H Z (v,θ)) ∧
    HasDerivAt H ((-1:ℝ)^k * speed B ε k v * (-Real.sin (v/δ))) v ∧
    HasDerivAt Z (speed B ε k v * Real.cos (v/δ)) v

def Core (B ε δ U : ℝ) : Prop :=
  ∃ G : Surface, ContDiff ℝ ∞ G ∧
    (∀ u, Function.Periodic (fun θ => G (u,θ)) (2*Real.pi)) ∧
    (∀ p, p.1 ∈ Icc 0 U → ∀ x y, fderiv ℝ G p x ⬝ᵥ fderiv ℝ G p y =
      (1 - B*ε^2*Real.exp (2*ε*p.1))*x.1*y.1 + Real.exp (2*ε*p.1)*x.2*y.2) ∧
    CoreEnd B ε δ 0 0 G ∧ CoreEnd B ε δ U 1 G

def CanCore : Prop :=
  ∀ B : ℝ, 0 ≤ B → ∃ δ U : ℝ, 0 < δ ∧ 0 < U ∧
    ∀ᶠ ε in 𝓝[>] (0:ℝ), Core B ε δ U

end HyperbolicSpace.Blocks
