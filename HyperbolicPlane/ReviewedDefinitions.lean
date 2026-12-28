import HyperbolicSpace.Definitions

/- The shared definitions for this module are in HyperbolicSpace.Definitions. -/

/-! Additional definitions from the earlier proof of the plane theorem. -/

noncomputable section

open scoped ContDiff

namespace HyperbolicPlane

def CorrectionConclusion (g : Tensor) (F : Family) (A : ℝ) : Prop :=
  ∃ L : ℕ, ∃ C > (0 : ℝ), ∃ N₀ ≥ 2, ∀ N ≥ N₀, ∃ f : Surface,
    (∀ p, AnalyticAt ℝ f p) ∧ metricEntries f = g ∧ ∀ p : Plane,
      ‖f p - F L N p‖ + ‖fderiv ℝ (f - F L N) p‖ ≤ C * weight N p.1 ^ (-A)

/-- Unproved statement of Proposition 6.1. -/
def CorrectionStatement : Prop :=
  ∀ (g : Tensor) (F : Family), (∀ L : ℕ, ∀ N ≥ 2, ContDiff ℝ ∞ (F L N)) →
    ∀ L₀ : ℕ, CorrectionData g F L₀ → RealError g F L₀ →
      ∀ A : ℝ, 0 < A → CorrectionConclusion g F A

end HyperbolicPlane

open scoped BigOperators Interval ContDiff Matrix

namespace HyperbolicPlane.Profiles

-- Standing choices from Section 3, held fixed before choosing the twist.
structure Seed where
  b : ℝ
  p₀ : ℝ
  amplitude : ℝ
  χ : ℝ → ℝ
  b_range : 0 < b ∧ b < 1
  p_pos : 0 < p₀
  root_margin : ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, δ ≤ 1 - b^2 - (p₀ * Real.arctan t)^2
  amplitude_gt : 4 * Real.pi < amplitude
  χ_smooth : ContDiff ℝ ∞ χ
  χ_ranges : ∀ s ∈ Set.Icc (0 : ℝ) 1, χ s ∈ Set.Icc (0 : ℝ) 1
  χ_left : ∀ s ∈ Set.Icc (0 : ℝ) (1/4), χ s = 0
  χ_right : ∀ s ∈ Set.Icc (3/4 : ℝ) 1, χ s = 1

def seedY (s : Seed) (c t : ℝ) : V 4 :=
  let p := s.p₀ * Real.arctan t
  let σ := Real.sqrt (1 - s.b^2 - (1 - c^2 / Real.cosh t^2) * p^2)
  ![p, s.b, σ * Real.cos t, σ * Real.sin t]

def ParallelFrame (s : Seed) (c : ℝ) (E : Frame) : Prop :=
  (∀ i, ContDiff ℝ ∞ (fun t => E t i)) ∧ ∀ t i j,
    dot (E t i) (E t j) = (if i = j then 1 else 0) ∧
    dot (E t i) (seedY s c t) = 0 ∧ dot (E t i) (deriv (seedY s c) t) = 0 ∧
    dot (E t i) (deriv (fun u => E u j) t) = 0

def template (A s u : ℝ) : V 2 :=
  let a := A * ((1-s)*Real.cos u + s*Real.cos (2*u))
  ![Real.cos a, Real.sin a]

def density (A s : ℝ) (ℓ : V 2) (u : ℝ) : ℝ :=
  let f := fun v => Real.exp (dot ℓ (template A s v))
  f u / mean f

def tilt (A s : ℝ) (η : V 2) : V 2 :=
  Classical.epsilon fun ℓ => mean (fun u => density A s ℓ u • template A s u) = η

def reparametrized (A s : ℝ) (η : V 2) (θ : ℝ) : V 2 :=
  let τ := fun v : ℝ => ∫ u in (0:ℝ)..v, density A s (tilt A s η) u
  template A s (Function.invFun τ θ)

def switching (s : Seed) : Cell → ℝ → ℝ
  | .center, _ => 0
  | .positive j, t => s.χ (t / width - j - 1)
  | .negative j, t => s.χ (-t / width - j - 1)

structure Geometry where
  seed : Seed
  speed : ℝ
  c : ℝ
  E : Frame
  cell : Cell

def projectedV (g : Geometry) (t : ℝ) : V 4 :=
  liftVec g.E t (coordinates g.E t (g.c • e₁))

def splitD (g : Geometry) (t : ℝ) : V 4 := g.c • e₁ - projectedV g t

def radius (g : Geometry) (t : ℝ) : ℝ :=
  Real.sqrt (Real.cosh t ^ 2 - dot (splitD g t) (splitD g t))

def bias (g : Geometry) (t : ℝ) : V 2 :=
  (radius g t)⁻¹ • rotate (-g.speed*t) (coordinates g.E t (projectedV g t))

def velocity (g : Geometry) (t θ : ℝ) : V 4 :=
  let R := radius g t
  let η := bias g t
  R • liftVec g.E t (rotate (g.speed*t)
    (reparametrized g.seed.amplitude (switching g.seed g.cell t) η θ))

def fullX (g : Geometry) (t θ : ℝ) : V 4 := splitD g t + velocity g t θ

def Qnormal (g : Geometry) (t θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let v := coordinates g.E t (velocity g t θ)
  fun i j => (if i = j then 1 else 0) - v i * v j / (radius g t)^2

def start (g : Geometry) : Coefficients :=
  ⟨0, fun i p => if i = 1 then primitive (fun θ => velocity g p.1 θ - projectedV g p.1) p.2
    else 0⟩

def nextSlow (g : Geometry) (a : Coefficients) (i : ℕ) (t : ℝ) : V 4 :=
  dualCombination (seedY g.seed g.c t) (g.c • e₁)
    (-(mean fun θ => ttSum a i (t,θ))/2)
    (-(mean fun θ => dot (fullX g t θ) (dt (a.U i) (t,θ)) + txSum a i (t,θ)))

def nextOscillation (g : Geometry) (a : Coefficients) (i : ℕ) : Map4 :=
  let h := fun (t θ : ℝ) => -dot (fullX g t θ) (y a i (t,θ)) - txSum a i (t,θ)
  let k₀ := fun (t θ : ℝ) => -(ttSum a (i+1) (t,θ) - mean (fun u => ttSum a (i+1) (t,u)))/2
  let T : Map4 := fun p =>
    dualCombination (seedY g.seed g.c p.1) (deriv (seedY g.seed g.c) p.1)
      (primitive (h p.1) p.2) (deriv (fun t => primitive (h t) p.2) p.1 - k₀ p.1 p.2)
  let q := fun (t θ : ℝ) => -(xxSum a i (t,θ))/2 - dot (fullX g t θ) (dx T (t,θ))
  let scaled := fun (t θ : ℝ) => (q t θ / (radius g t)^2) • velocity g t θ
  let J := fun (t θ : ℝ) => scaled t θ - liftVec g.E t
    (Qnormal g t θ *ᵥ (fun i j => mean (fun u => Qnormal g t u i j) : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ *ᵥ coordinates g.E t (mean (scaled t)))
  fun p => T p + primitive (J p.1) p.2

def coefficients (g : Geometry) : ℕ → Coefficients
  | 0 => start g
  | n+1 =>
    let i := n+1
    let a := coefficients g n
    let b := {a with m := Function.update a.m i (nextSlow g a i)}
    {b with U := Function.update b.U (i+1) (nextOscillation g b i)}

-- The frame for each possible translation speed is part of the standing choices.
structure FrameChoice (s : Seed) where
  frameAt : ℝ → Frame
  parallel : ∀ c, 0 < c → c < 1/2 → ParallelFrame s c (frameAt c)

def slowCurve (s : Seed) (twist c : ℝ) (E : Frame) (L N : ℕ) (t : ℝ) : V 4 :=
  ∫ u in (0:ℝ)..t, seedY s c u +
    ∑ i ∈ Finset.Icc 1 L, (inverseFrequency N (cellAt u))^i •
      (coefficients ⟨s, twist, c, E, cellAt u⟩ L).m i u

def constructed (s : Seed) (twist c : ℝ) (E : Frame) : Approximation where
  slow := slowCurve s twist c E
  m L _ cell := (coefficients ⟨s, twist, c, E, cell⟩ L).m
  U L _ cell := (coefficients ⟨s, twist, c, E, cell⟩ L).U
  F L N p :=
    let cell := cellAt p.1
    let z := inverseFrequency N cell
    WithLp.toLp 2 (slowCurve s twist c E L N p.1 + (c*p.2) • e₁ +
      ∑ i ∈ Finset.Icc 1 L, z^i •
        (coefficients ⟨s, twist, c, E, cell⟩ L).U i (p.1, p.2 / z))

def Admissible (s : Seed) (twist c : ℝ) (E : Frame) : Prop :=
  0 < twist ∧ 0 < c ∧ c < 1/2 ∧ ParallelFrame s c E ∧
  ∀ t, let g : Geometry := ⟨s, twist, c, E, .center⟩
       0 < radius g t ∧ dot (bias g t) (bias g t) ≤ (1/4 : ℝ)^2

def shearRate (s : Seed) (c t : ℝ) : ℝ := c * (s.p₀ * Real.arctan t) / Real.cosh t^2

def target (s : Seed) (c : ℝ) : Tensor := fun p =>
  let b := shearRate s c p.1
  let a := Real.cosh p.1
  ![1 + a^2 * b^2, a^2*b, a^2]

def gamma (s : Seed) (c t : ℝ) : V 4 := ∫ u in (0:ℝ)..t, seedY s c u

structure Expansion (s : Seed) (twist c : ℝ) (E : Frame) (A : Approximation) (L N : ℕ) : Prop where
  smooth : ContDiff ℝ ∞ (A.F L N)
  smoothSlow : ContDiff ℝ ∞ (A.slow L N)
  initial : A.slow L N 0 = gamma s c 0
  regularU : ∀ cell i, i ∈ Finset.Icc 1 L → ∀ p, belongs cell p.1 →
    ContDiffAt ℝ ∞ (A.U L N cell i) p
  regularM : ∀ cell i, i ∈ Finset.Icc 1 L → ∀ t, belongs cell t → ContDiffAt ℝ ∞ (A.m L N cell i) t
  position : ∀ cell (p : Plane), belongs cell p.1 →
    let k : ℝ := N * multiplier cell
    A.F L N p = WithLp.toLp 2 (A.slow L N p.1 + (c * p.2) • e₁ +
      ∑ i ∈ Finset.Icc 1 L, (k⁻¹)^i • A.U L N cell i (p.1, k*p.2))
  slowVelocity : ∀ cell t, belongs cell t → deriv (A.slow L N) t = seedY s c t +
    ∑ i ∈ Finset.Icc 1 L, (inverseFrequency N cell)^i • A.m L N cell i t
  periodic : ∀ cell i, i ∈ Finset.Icc 1 L → ∀ t, belongs cell t →
    Function.Periodic (fun θ => A.U L N cell i (t,θ)) (2*Real.pi)
  zeroMean : ∀ cell i, i ∈ Finset.Icc 1 L → ∀ t, belongs cell t →
    mean (fun θ => A.U L N cell i (t,θ)) = 0
  first : ∀ cell t, belongs cell t → ∀ θ,
    let g : Geometry := ⟨s, twist, c, E, cell⟩
    A.U L N cell 1 (t,θ) = primitive (fun u => velocity g t u - projectedV g t) θ

structure Bounds (s : Seed) (c : ℝ) (A : Approximation) (L : ℕ) : Prop where
  profiles : ∀ j h : ℕ, ∃ C > (0 : ℝ), ∀ N ≥ 1, ∀ cell i, i ∈ Finset.Icc 1 L →
    ∀ p : Plane, belongs cell p.1 →
      ‖mixedD j h (A.U L N cell i) p‖ ≤ C * Real.cosh p.1^(3*i-2)
  means : ∀ j : ℕ, ∃ C > (0 : ℝ), ∀ N ≥ 1, ∀ cell i, i ∈ Finset.Icc 1 L →
    ∀ t, belongs cell t → ‖iteratedDeriv j (A.m L N cell i) t‖ ≤ C * Real.cosh t^(3*i-1)
  defect : ∀ j h : ℕ, ∃ C > (0 : ℝ), ∀ N ≥ 1, ∀ p k,
    |mixedD j h (fun u => metricEntries (A.F L N) u k - target s c u k) p| ≤
      C * (N : ℝ)^((h : ℤ)-L) * Real.cosh p.1^(8*(h : ℤ)+2-5*L)
  positiveJets : ∀ r : ℕ, 0 < r → ∃ C > (0 : ℝ), ∀ N ≥ 1, ∀ j h : ℕ, j+h = r →
    ∀ p : Plane, ‖mixedD j h (A.F L N) p‖ ≤ C * (weight N p.1)^r
  slowPosition : ∃ C > (0 : ℝ), ∀ N ≥ 1, ∀ t, ‖A.slow L N t - gamma s c t‖ ≤ C / N
  slowJet : ∀ j : ℕ, ∃ C > (0 : ℝ), ∀ N ≥ 1, ∀ t,
    ‖iteratedDeriv j (fun u => deriv (A.slow L N) u - seedY s c u) t‖ ≤ C / N / Real.cosh t^6

def Approximates (s : Seed) (twist c : ℝ) (E : Frame) (A : Approximation) : Prop :=
  ∀ L ≥ 2, (∀ N ≥ 1, Expansion s twist c E A L N) ∧ Bounds s c A L

def ApproximationStatement : Prop :=
  ∀ s twist c E, Admissible s twist c E → ∃ A, Approximates s twist c E A

def ProperEmbedding (F : Surface) : Prop :=
  Topology.IsEmbedding F ∧ IsProperMap F ∧ ∀ p, Function.Injective (fderiv ℝ F p)

def Tolerated (ε : ℝ) (H : Surface) : Prop :=
  ∀ p, ‖H p‖ + ‖partialD 0 H p‖ + ‖partialD 1 H p‖ ≤ ε / Real.cosh p.1^2

def TubeConclusion (F : Family) : Prop :=
  ∃ ε > (0 : ℝ), ∀ L ≥ 2, ∃ N₀ ≥ 1, ∀ N ≥ N₀,
    (∀ H : Surface, ContDiff ℝ 1 H → Tolerated ε H →
      ContDiff ℝ 1 (F L N + H) ∧ ProperEmbedding (F L N + H)) ∧
    ContDiff ℝ ∞ (F L N) ∧ ProperEmbedding (F L N)

def TubeStatement : Prop :=
  ∀ s twist c E, Admissible s twist c E → TubeConclusion (constructed s twist c E).F

def WithParameters (s : Seed) (frames : FrameChoice s) (claim : Family → Prop) : Prop :=
  ∃ twist c : ℝ, Admissible s twist c (frames.frameAt c) ∧ claim (constructed s twist c (frames.frameAt c)).F

def InverseStatement : Prop := ∀ s frames, WithParameters s frames HasUniformInverse

def FiniteTypeStatement : Prop := ∀ s frames, WithParameters s frames FiniteTypeConclusion

end HyperbolicPlane.Profiles
