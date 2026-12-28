import HyperbolicSpace.Definitions
import HyperbolicSpace.Metric
import HyperbolicSpace.Strip

/- The shared definitions for this module are in HyperbolicSpace.Definitions. -/

/-! The full strip in §11. We start all radii equal and apply two
changes of winding in each coordinate over total height log 9. -/

noncomputable section
open Filter Set
open scoped ContDiff Topology

namespace HyperbolicSpace.Blocks

abbrev Levels (r : ℕ) := Fin r → ℕ

variable {r : ℕ}

def radialSum (a : ℝ) (k : Levels r) : ℝ := ∑ i, (radius a (k i))^2

def axial (R t : ℝ) : ℝ := ∫ u in (0:ℝ)..t, Real.sqrt (1-R*Real.exp (2*u))

def collar (a : ℝ) (k : Levels r) (p : Point r) : Space r
  | none => ![0, axial (radialSum a k) p.1]
  | some i => circle a (k i) p.1 (p.2 i)

def shiftX (a : ℝ) (z : Fin r → ℤ) (p : Point r) : Point r :=
  (p.1, p.2 + fun i => (z i : ℝ) * (2*Real.pi*a))

def Piece (a b c : ℝ) (k l : Levels r) : Prop :=
  ∃ (J : Point r → Space r) (v w : Space r),
    (∀ p, p.1 ∈ Icc b c → ContDiffAt ℝ ∞ J p) ∧
    (∀ p, p.1 ∈ Icc b c → ∀ x y,
      pairDot (fderiv ℝ J p x) (fderiv ℝ J p y) = metric p x y) ∧
    (∀ (z : Fin r → ℤ) (p : Point r), p.1 ∈ Icc b c →
      ∀ᶠ q in 𝓝 p, J (shiftX a z q) = J q) ∧
    (∀ p : Point r, p.1 = b → ∀ᶠ q in 𝓝 p, J q = collar a k q + v) ∧
    (∀ p : Point r, p.1 = c → ∀ᶠ q in 𝓝 p, J q = collar a l q + w)

def increment (k : Levels r) (i : Fin r) : Levels r := Function.update k i (k i + 1)

def CanChange (r : ℕ) : Prop :=
  ∀ (b c : ℝ), b < c → ∀ (k : Levels r) (i : Fin r),
    ∀ᶠ a in 𝓝[>] (0:ℝ), Piece a b c k (increment k i)

end HyperbolicSpace.Blocks
