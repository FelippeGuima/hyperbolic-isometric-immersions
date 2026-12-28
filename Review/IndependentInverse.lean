import Mathlib

/-!
An independent reading of §§2, 3 and 5.  The two targets at the end are
propositions, not proofs.  The fixed functions selecting the profiles are
parameters.  No approximation data are hidden in the operator itself.
-/
set_option autoImplicit false
set_option relaxedAutoImplicit false
open scoped ContDiff RealInnerProductSpace

noncomputable section
namespace IndependentInverse

abbrev Plane := ℝ × ℝ
abbrev Ambient := EuclideanSpace ℝ (Fin 4)
abbrev Surface := Plane → Ambient
abbrev Family := ℕ → ℕ → Surface
abbrev Tensor := Plane → Fin 3 → ℝ

section CoordinateDerivatives
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def Dt (f : Plane → E) (p : Plane) : E := fderiv ℝ f p (1, 0)
def Dx (f : Plane → E) (p : Plane) : E := fderiv ℝ f p (0, 1)
def partials (t x : ℕ) (f : Plane → E) : Plane → E :=
  Dt^[t] (Dx^[x] f)
end CoordinateDerivatives

/-- The three coordinates are tt, tx and xx.  The mixed entry occurs once. -/
def metricVariation (f v : Surface) (p : Plane) : Fin 3 → ℝ :=
  ![2 * ⟪Dt f p, Dt v p⟫,
    ⟪Dt f p, Dx v p⟫ + ⟪Dx f p, Dt v p⟫,
    2 * ⟪Dx f p, Dx v p⟫]

/-- The input tensor jet contains its value. -/
abbrev Multi (q : ℕ) :=
  {σ : Fin (q+1) × Fin (q+1) // σ.1.val + σ.2.val ≤ q}

/-- In contrast the surface jet excludes its value. -/
abbrev PositiveMulti (j : ℕ) :=
  {σ : Fin (j+1) × Fin (j+1) // 0 < σ.1.val + σ.2.val ∧ σ.1.val + σ.2.val ≤ j}

abbrev JetIndex (j : ℕ) := PositiveMulti j × Fin 4
abbrev Jet (j : ℕ) := JetIndex j → ℝ

def jet (j : ℕ) (f : Surface) (p : Plane) : Jet j :=
  fun ⟨σ, i⟩ => partials σ.val.1.val σ.val.2.val f p i

/-- Keep the chosen polynomials, even when reducible by a common factor. -/
structure Entry (j : ℕ) where
  numerator : MvPolynomial (JetIndex j) ℝ
  denominator : MvPolynomial (JetIndex j) ℝ

abbrev Coefficients (q j : ℕ) := Multi q → Fin 4 → Fin 3 → Entry j

section Operator
variable {q j : ℕ}

def divisor (A : Coefficients q j) (u : Jet j) (σ : Multi q) (i : Fin 4) (r : Fin 3) : ℝ :=
  MvPolynomial.eval u (A σ i r).denominator

def regular (A : Coefficients q j) (u : Jet j) : Prop :=
  ∀ σ i r, divisor A u σ i r ≠ 0

/-- Matrix action on the tensor jet, hence a linear differential expression
of order at most q on smooth tensor fields. -/
def operator (A : Coefficients q j) (f : Surface) (h : Tensor) (p : Plane) : Ambient :=
  WithLp.toLp 2 fun i : Fin 4 =>
    ∑ σ : Multi q, ∑ r : Fin 3,
      (MvPolynomial.eval (jet j f p) (A σ i r).numerator / divisor A (jet j f p) σ i r) *
        partials σ.val.1.val σ.val.2.val h p r

/-- This identity applies at arbitrary smooth maps, pointwise on the domain
where the specified polynomial denominators are nonzero. -/
def isRightInverse (A : Coefficients q j) : Prop :=
  ∀ (f : Surface) (h : Tensor), ContDiff ℝ ∞ f → ContDiff ℝ ∞ h →
    ∀ p : Plane, regular A (jet j f p) → metricVariation f (operator A f h) p = h p

def W (N : ℕ) (p : Plane) : ℝ := (N : ℝ) * (2 + Real.cosh p.1)^8

def divisorBound (A : Coefficients q j) (F : Family) (E₀ : ℝ) : Prop :=
  ∀ L : ℕ, 4 ≤ L → ∃ cL : ℝ, 0 < cL ∧ ∃ N₀ : ℕ, 1 ≤ N₀ ∧
    ∀ N : ℕ, N₀ ≤ N → ∀ (p : Plane) (σ : Multi q) (i : Fin 4) (r : Fin 3),
      cL * W N p ^ (-E₀) ≤ |divisor A (jet j (F L N) p) σ i r|

/-- The whole operator, jet order and exponent are fixed before L and N.
The convention j ≥ 1, E₀ ≥ 0 is explicit in the use of this result in §6. -/
def inverseConclusion (F : Family) : Prop :=
  ∃ q j : ℕ, 1 ≤ j ∧ ∃ E₀ : ℝ, 0 ≤ E₀ ∧ ∃ A : Coefficients q j,
    isRightInverse A ∧ divisorBound A F E₀
end Operator

/-! The cleared curl in any coordinates, with second coordinate called x. -/
def frame (f : Surface) (p : Plane) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j => ![Dt f p, Dx f p, Dt (Dt f) p, Dt (Dx f) p] j i

def delta (f : Surface) (p : Plane) : ℝ := (frame f p).det

/-- The four components solve (iv-global-frame) wherever Δ ≠ 0.
The last component is twice the mixed coefficient. -/
def frameCoordinates (f : Surface) (p : Plane) (i : Fin 4) : ℝ :=
  (frame f p).cramer (fun r => -Dx (Dx f) p r) i / delta f p

def Qtt (f : Surface) (p : Plane) : ℝ := frameCoordinates f p 2
def Qtx (f : Surface) (p : Plane) : ℝ := frameCoordinates f p 3 / 2
def detQ (f : Surface) (p : Plane) : ℝ := Qtt f p - Qtx f p ^ 2

/-- Components of γ − div Q. The constant Qˣˣ = 1 contributes no derivative. -/
def residualT (f : Surface) (p : Plane) : ℝ :=
  frameCoordinates f p 0 - (Dt (Qtt f) p + Dx (Qtx f) p)
def residualX (f : Surface) (p : Plane) : ℝ :=
  frameCoordinates f p 1 - Dt (Qtx f) p

def Zt (f : Surface) (p : Plane) : ℝ :=
  residualT f p - Qtx f p * residualX f p
def Zx (f : Surface) (p : Plane) : ℝ :=
  Qtt f p * residualX f p - Qtx f p * residualT f p

/-- (iv-curl) uses no division by det Q. -/
def clearedCurl (f : Surface) (p : Plane) : ℝ :=
  detQ f p * (Dt (Zx f) p - Dx (Zt f) p)
    - Dt (detQ f) p * Zx f p + Dx (detQ f) p * Zt f p

/-! The strip with index zero is central. The two end strips with the same
frequency and deformation parameter are tested together using |t|. -/
def h₀ : ℝ := Real.log 2 / 8

def onStrip : ℕ → ℝ → Prop
  | 0, t => |t| ≤ h₀
  | j+1, t => ((j : ℝ) + 1) * h₀ ≤ |t| ∧ |t| ≤ ((j : ℝ) + 2) * h₀

def frequency (N : ℕ) : ℕ → ℝ
  | 0 => N
  | j+1 => (N : ℝ) * 2^j

def angular (F : Surface) (k : ℝ) : Surface := fun p => F (p.1, p.2 / k)

def curlSum (J : ℕ) (f : Surface) (p : Plane) : ℝ :=
  ∑ j ∈ Finset.range (J+1), (Dx^[j] (clearedCurl f) p)^2

/-- In (t,θ) we recompute Q with Qᶿᶿ = 1 using the reparametrized map.
The Δ clause records definedness of the frame used to form the curl. -/
def typeConclusion (F : Family) : Prop :=
  ∃ J : ℕ, ∃ η₀ : ℝ, 0 < η₀ ∧
    ∀ L : ℕ, 4 ≤ L → ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      ∀ (strip : ℕ) (p : Plane), onStrip strip p.1 →
        let f := angular (F L N) (frequency N strip)
        delta f p ≠ 0 ∧ η₀ ≤ curlSum J f p

/-- The literal displayed lower bound alone. In use this follows from
typeConclusion, which also guards the definition of T. -/
def typeEstimate (F : Family) : Prop :=
  ∃ J : ℕ, ∃ η₀ : ℝ, 0 < η₀ ∧
    ∀ L : ℕ, 4 ≤ L → ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      ∀ (strip : ℕ) (p : Plane), onStrip strip p.1 →
        η₀ ≤ curlSum J (angular (F L N) (frequency N strip)) p

theorem typeConclusion.estimate {F : Family} (h : typeConclusion F) : typeEstimate F := by
  obtain ⟨J, η₀, hη, h⟩ := h
  refine ⟨J, η₀, hη, fun L hL => ?_⟩
  obtain ⟨N₀, hN₀, h'⟩ := h L hL
  exact ⟨N₀, hN₀, fun N hN strip p hp => (h' N hN strip p hp).2⟩

/-! Fixed data from §3.  We use a smooth extension of the cutoff that stays
constant off [0,1]. This makes derivatives on the closed ends unambiguous.
The balancing equation specifies the unique root, without needing to choose
a value of the root function off [0,1]. -/
def average {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (g : ℝ → E) : E :=
  (2 * Real.pi)⁻¹ • ∫ θ in (0 : ℝ)..(2 * Real.pi), g θ

def wave (s θ : ℝ) : ℝ := (1 - s) * Real.sin θ + s * Real.sin (2 * θ)
def ψ (root : ℝ → ℝ) (s θ : ℝ) : ℝ := 2 * Real.arctan (root s * wave s θ)

def fixedData (c : ℝ) (χ root : ℝ → ℝ) : Prop :=
  0 < c ∧ c < 1 ∧
  ContDiff ℝ ∞ χ ∧ (∀ u, χ u ∈ Set.Icc (0 : ℝ) 1) ∧
  (∀ u, u ≤ 1 / 4 → χ u = 0) ∧ (∀ u, 3 / 4 ≤ u → χ u = 1) ∧
  ContDiffOn ℝ ∞ root (Set.Icc (0 : ℝ) 1) ∧
  ∀ s ∈ Set.Icc (0 : ℝ) 1, 0 < root s ∧ average (fun θ => Real.cos (ψ root s θ)) = 0

def deformation (χ : ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0, _ => 0
  | j+1, t => χ (|t| / h₀ - (j : ℝ) - 1)

def phase (χ root : ℝ → ℝ) (Ω : ℝ) (strip : ℕ) (p : Plane) : ℝ :=
  Ω * p.1 + ψ root (deformation χ strip p.1) p.2

def radius (c t : ℝ) : ℝ := Real.sqrt (Real.cosh t ^ 2 - c ^ 2)

/-- The condition actually used before the statement of Lemma 5.2. -/
def twistBound (c : ℝ) (χ root : ℝ → ℝ) (Ω : ℝ) : Prop :=
  ∀ (strip : ℕ) (p : Plane), onStrip strip p.1 →
    3 < (radius c p.1 / Real.cosh p.1) * Dt (phase χ root Ω strip) p

def e₁ : Ambient := EuclideanSpace.single 0 1

def Y (c t : ℝ) : Ambient :=
  let ρ := Real.tanh (t / 2)
  let q := (Real.sqrt (1 + (1 - c^2 / Real.cosh t ^ 2) * ρ^2))⁻¹
  WithLp.toLp 2 ![q * ρ, q, 0, 0]

def V (c : ℝ) (χ root : ℝ → ℝ) (Ω : ℝ) (strip : ℕ) (p : Plane) : Ambient :=
  let φ := phase χ root Ω strip p
  radius c p.1 • (WithLp.toLp 2 ![0, 0, Real.cos φ, Real.sin φ] : Ambient)

/-! The next block identifies the particular profile choices of the paper.
Neither the right inverse nor the finite-type condition occurs here.
Zero mean, periodicity and the specified angular derivative determine a
periodic primitive uniquely.  The equations (os-pairings) give the
component in the plane. The mean correction in (os-primitive) fixes
the remaining freedom in the normal component. -/
structure Profiles where
  m : ℕ → ℝ → Ambient
  U : ℕ → Surface

def inPlane (v : Ambient) : Prop := v 2 = 0 ∧ v 3 = 0
def normalPart (v : Ambient) : Ambient := WithLp.toLp 2 ![0, 0, v 2, v 3]

def Ycoef (c : ℝ) (P : Profiles) (i : ℕ) (p : Plane) : Ambient :=
  if i = 0 then Y c p.1 else P.m i p.1 + Dt (P.U i) p

def Xcoef (c : ℝ) (v : Surface) (P : Profiles) (i : ℕ) (p : Plane) : Ambient :=
  if i = 0 then c • e₁ + v p else Dx (P.U (i+1)) p

def convolution (A B : ℕ → Surface) (i : ℕ) (p : Plane) : ℝ :=
  ∑ r ∈ Finset.Ico 1 i, ⟪A r p, B (i-r) p⟫

def meanEquations (c : ℝ) (v : Surface) (P : Profiles) (i : ℕ) (t : ℝ) : Prop :=
  let A := Ycoef c P
  let B := Xcoef c v P
  2 * ⟪Y c t, P.m i t⟫ = -average (fun θ => convolution A A i (t, θ)) ∧
  c * P.m i t 0 = -average (fun θ =>
    ⟪B 0 (t, θ), Dt (P.U i) (t, θ)⟫ + convolution A B i (t, θ))

/-- u is the t-dependent vector obtained by inverting the mean projection
on the normal two-plane. The integral equation records that inversion and
the last line is the angular derivative of T + I J. -/
def nextProfile (c : ℝ) (v : Surface) (P : Profiles) (i : ℕ) (t : ℝ) : Prop :=
  let A := Ycoef c P
  let B := Xcoef c v P
  let U := P.U (i+1)
  let R₂ := radius c t ^ 2
  let residual := fun θ : ℝ =>
    -(convolution B B i (t, θ)) / 2 - c * Dx U (t, θ) 0
  let proj := fun (θ : ℝ) (u : Ambient) =>
    u - (⟪v (t, θ), u⟫ / R₂) • v (t, θ)
  let raw := fun θ : ℝ => (residual θ / R₂) • v (t, θ)
  ∃ u : Ambient, u 0 = 0 ∧ u 1 = 0 ∧
    average (fun θ => proj θ u) = average raw ∧
    ∀ θ : ℝ,
      let p := (t, θ)
      ⟪Y c t, Dx U p⟫ = -⟪B 0 p, A i p⟫ - convolution A B i p ∧
      ⟪Y c t, Dt U p⟫ =
        -(convolution A A (i+1) p - average (fun z => convolution A A (i+1) (t, z))) / 2 ∧
      normalPart (Dx U p) = raw θ - proj θ u

def profileRecursion (c : ℝ) (v : Surface) (L strip : ℕ) (P : Profiles) : Prop :=
  ∀ t : ℝ, onStrip strip t →
    (∀ θ : ℝ, Dx (P.U 1) (t, θ) = v (t, θ)) ∧
    ∀ i : ℕ, 1 ≤ i → i ≤ L →
      ContDiffAt ℝ ∞ (P.m i) t ∧ inPlane (P.m i t) ∧
      (∀ θ : ℝ, ContDiffAt ℝ ∞ (P.U i) (t, θ)) ∧
      Function.Periodic (fun θ => P.U i (t, θ)) (2 * Real.pi) ∧
      average (fun θ => P.U i (t, θ)) = 0 ∧
      meanEquations c v P i t ∧ (i < L → nextProfile c v P i t)

/-- The strip profiles are fixed before N. Values for L < 2 and N = 0
play no role. The integral of Y at zero is zero, fixing the initial value. -/
def sectionThree (c : ℝ) (χ root : ℝ → ℝ) (Ω : ℝ) (F : Family) : Prop :=
  ∀ L : ℕ, 2 ≤ L → ∃ P : ℕ → Profiles,
    (∀ strip, profileRecursion c (V c χ root Ω strip) L strip (P strip)) ∧
    ∀ N : ℕ, 1 ≤ N → ContDiff ℝ ∞ (F L N) ∧
      ∃ Γ : ℝ → Ambient, ContDiff ℝ ∞ Γ ∧ Γ 0 = 0 ∧
        ∀ strip : ℕ, ∀ t : ℝ, onStrip strip t →
          let k := frequency N strip
          let z := k⁻¹
          deriv Γ t = Y c t + ∑ i ∈ Finset.Icc 1 L, z^i • (P strip).m i t ∧
          ∀ x : ℝ, F L N (t, x) = Γ t + (c * x) • e₁ +
            ∑ i ∈ Finset.Icc 1 L, z^i • (P strip).U i (t, k*x)

/-! Targets. The constants c, χ and root are fixed first. F is the family
from the recursion with the speed still available as a parameter in 5.1.
By 5.2 the speed has already been fixed to meet (iv-twist-bound). -/
def proposition51 (c : ℝ) (χ root : ℝ → ℝ) (F : ℝ → Family) : Prop :=
  fixedData c χ root → (∀ Ω : ℝ, 0 < Ω → sectionThree c χ root Ω (F Ω)) →
    ∃ Ω : ℝ, 0 < Ω ∧ inverseConclusion (F Ω)

def lemma52 (c : ℝ) (χ root : ℝ → ℝ) (Ω : ℝ) (F : Family) : Prop :=
  fixedData c χ root → 0 < Ω → twistBound c χ root Ω →
    sectionThree c χ root Ω F → typeConclusion F

end IndependentInverse
