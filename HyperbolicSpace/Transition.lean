import HyperbolicSpace.Blocks
import HyperbolicSpace.LinearInverse

noncomputable section
open Set Filter
open scoped ContDiff Topology

namespace HyperbolicSpace.Blocks
open HyperbolicSpace.Annulus

def endMap (B d : ℝ) (k : ℕ) (p : Plane) : Vec :=
  ![circle d k p.1 p.2 0, circle d k p.1 p.2 1, 0,
    axial (B*d^2 + (radius d k)^2) p.1]

/-- A change in one angular variable. The inactive circles will use
B d² exp(2t) of the radial coefficient. -/
def Transition (B d b c : ℝ) : Prop :=
  ∃ (F : Surface) (v w : Vec),
    (∀ p, p.1 ∈ Icc b c → ContDiffAt ℝ ∞ F p) ∧
    (∀ p, p.1 ∈ Icc b c → ∀ x y,
      fderiv ℝ F p x ⬝ᵥ fderiv ℝ F p y =
        (1 - B*d^2*Real.exp (2*p.1))*x.1*y.1 + Real.exp (2*p.1)*x.2*y.2) ∧
    (∀ t, Function.Periodic (fun x => F (t,x)) (2*Real.pi*d)) ∧
    (∀ p : Plane, p.1 = b → ∀ᶠ q in 𝓝 p, F q = endMap B d 0 q + v) ∧
    (∀ p : Plane, p.1 = c → ∀ᶠ q in 𝓝 p, F q = endMap B d 1 q + w)

def CanTransition : Prop :=
  ∀ B : ℝ, 0 ≤ B → ∀ b c : ℝ, b < c → ∀ᶠ d in 𝓝[>] (0:ℝ), Transition B d b c

end HyperbolicSpace.Blocks
