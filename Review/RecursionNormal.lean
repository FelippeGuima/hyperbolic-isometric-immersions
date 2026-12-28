import Review.RecursionProjection

/-! The normal component of the explicit primitive in (3.13).
The tangent velocity has zero last two coordinates. Its contribution
to the last equation is precisely c times its first coordinate, which
is unchanged by adding the normal primitive. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open Filter Set Topology
open scoped ContDiff Real RealInnerProductSpace Matrix
open HyperbolicPlane.Profiles
open HyperbolicPlane.Profiles.Planar
namespace IndependentInverse.Recursion
variable {c Ω : ℝ} {χ root : ℝ → ℝ} {b L i N : ℕ} {t : ℝ}



open Planar.CollarRecursion
open private slice_angle from Manuscript.Planar.OscillationPairings
open private step_sums from Manuscript.Planar.MetricCancellation

variable {g : Planar.Geometry} {a : HyperbolicPlane.Profiles.Coefficients}

def forcing (c t r : ℝ) (v w : Ambient) : Ambient :=
  ((-r/2 - c * w 0) / radius c t ^ 2) • v

def solution (g : Planar.Geometry) (a : HyperbolicPlane.Profiles.Coefficients) (i : ℕ) (t : ℝ) : Vec 2 :=
  (matrixMean g t)⁻¹ *ᵥ coordinates g.E t (mean (fun θ => scaled g a i (t,θ)))

theorem tangent_ends (hg : Planar.Admissible g.seed g.speed g.c g.E)
    (a : HyperbolicPlane.Profiles.Coefficients) (i : ℕ) (p : Plane) : T g a i p 2 = 0 ∧ T g a i p 3 = 0 := by
  have hY := IndependentApproximation.Y_planar g.c p.1
  have hC := IndependentApproximation.deriv_Y_planar hg.2.1 hg.2.2.1 p.1
  simp only [T,dualCombination,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
    deriv_seedY g.seed hg.2.1 hg.2.2.1,Planar.seedY]
  simp [hY.1,hY.2,hC.1,hC.2]

theorem tangent_velocity_ends (hg : Planar.Admissible g.seed g.speed g.c g.E)
    (hp : StepProfiles g a i) (t θ : ℝ) :
    dx (T g a i) (t,θ) 2 = 0 ∧ dx (T g a i) (t,θ) 3 = 0 := by
  have hd := hasDerivAt_pi.mp (slice_angle hp.tangent.smooth t θ)
  constructor
  · exact (hd 2).unique ((hasDerivAt_const θ (0:ℝ)).congr_of_eventuallyEq
      (Eventually.of_forall fun u => (tangent_ends hg a i (t,u)).1))
  · exact (hd 3).unique ((hasDerivAt_const θ (0:ℝ)).congr_of_eventuallyEq
      (Eventually.of_forall fun u => (tangent_ends hg a i (t,u)).2))

theorem J_first (hg : Planar.Admissible g.seed g.speed g.c g.E)
    (a : HyperbolicPlane.Profiles.Coefficients) (i : ℕ) (t θ : ℝ) : J g a i (t,θ) 0 = 0 ∧ J g a i (t,θ) 1 = 0 := by
  obtain ⟨h₁,h₂⟩ := velocity_normal hg t θ
  simp [J,scaled,h₁,h₂,hg.2.2.2.2,liftVec,normalFrame]

theorem J_derivative (hp : StepProfiles g a i) (hd : OscillationData univ g a i)
    (t θ : ℝ) :
    dx (Planar.nextOscillation g a i) (t,θ) = dx (T g a i) (t,θ) + J g a i (t,θ) := by
  have hA : SmoothProfile (fun p : Plane => primitive (fun v => J g a i (p.1,v)) p.2) :=
    hp.normal.primitive (fun s => hd.normalMean s trivial)
  have hU : ContDiff ℝ ∞ (Planar.nextOscillation g a i) := hp.tangent.smooth.add hA.smooth
  exact (slice_angle hU t θ).unique ((slice_angle hp.tangent.smooth t θ).add
    (primitive_hasDerivAt (hd.normal t trivial).continuous θ))

theorem force_eq (hg : Planar.Admissible g.seed g.speed g.c g.E)
    (hp : StepProfiles g a i) (hd : OscillationData univ g a i) (t θ : ℝ) :
    forcing g.c t (xxSum a i (t,θ)) (toSpace (Planar.velocity g t θ))
      (toSpace (dx (Planar.nextOscillation g a i) (t,θ))) =
      toSpace (scaled g a i (t,θ)) := by
  have hT := tangent_velocity_ends hg hp t θ
  have hV := velocity_normal hg t θ
  have hq : dot (Planar.fullX g t θ) (dx (T g a i) (t,θ)) =
      g.c * dx (T g a i) (t,θ) 0 := by
    rw [Planar.fullX,splitD_eq hg]
    simp [dot,Fin.sum_univ_four,hT.1,hT.2,hV.1,hV.2,HyperbolicPlane.Profiles.e₁]
  rw [forcing,J_derivative hp hd,scaled,map_smul,q]
  simp only [hq,Planar.radius_eq hg,radius]
  change ((-_ / 2 - g.c * (dx (T g a i) (t,θ) + J g a i (t,θ)) 0) / _) • _ = _
  rw [Pi.add_apply,(J_first hg a i t θ).1,add_zero]

theorem J_projection (hg : Planar.Admissible g.seed g.speed g.c g.E)
    (a : HyperbolicPlane.Profiles.Coefficients) (i : ℕ) (t θ : ℝ) :
    toSpace (J g a i (t,θ)) = toSpace (scaled g a i (t,θ)) -
      projection g.c t (toSpace (Planar.velocity g t θ)) (lift g t (solution g a i t)) := by
  rw [proj_model hg,J,map_sub]
  rfl

def NormalSolve (g : Planar.Geometry) (t : ℝ) (C : ℝ → ℝ) (w : ℝ → Ambient) : Prop :=
  let F := fun θ => forcing g.c t (C θ) (toSpace (Planar.velocity g t θ)) (w θ)
  let A := fun θ => projection g.c t (toSpace (Planar.velocity g t θ))
  ∃ u : Ambient, u 0 = 0 ∧ u 1 = 0 ∧ average (fun θ => A θ u) = average F ∧
    ∀ θ, normalPart (w θ) = F θ - A θ u

theorem normal_step (hg : Planar.Admissible g.seed g.speed g.c g.E)
    (hp : StepProfiles g a i) (hd : OscillationData univ g a i) (t : ℝ) :
    NormalSolve g t (fun θ => xxSum a i (t,θ))
      (fun θ => toSpace (dx (Planar.nextOscillation g a i) (t,θ))) := by
  let u := lift g t (solution g a i t)
  let A := fun θ => projection g.c t (toSpace (Planar.velocity g t θ)) u
  let W := fun θ => toSpace (scaled g a i (t,θ))
  let B := fun θ => toSpace (J g a i (t,θ))
  have hJ (θ : ℝ) : B θ = W θ - A θ := J_projection hg a i t θ
  have hu : u 0 = 0 ∧ u 1 = 0 := by rw [show u = _ from lift_explicit hg t (solution g a i t)]; exact ⟨rfl,rfl⟩
  unfold NormalSolve
  simp only [force_eq hg hp hd]
  refine ⟨u,hu.1,hu.2,?_,?_⟩
  · have hW : Continuous W := toSpace.continuous.comp (hd.projected t trivial).continuous
    have hB : Continuous B := toSpace.continuous.comp (hd.normal t trivial).continuous
    have h0 : mean B = 0 := (mean_linear toSpace (hd.normal t trivial).continuous).trans
      ((congrArg toSpace (hd.normalMean t trivial)).trans (map_zero _))
    have hA : A = W - B := funext fun θ => by rw [Pi.sub_apply,hJ,sub_sub_cancel]
    change mean A = mean W
    rw [hA,mean_sub hW hB,h0,sub_zero]
  · intro θ
    change _ = W θ - A θ
    rw [← hJ,J_derivative hp hd]
    change normalPart (WithLp.toLp 2 (dx (T g a i) (t,θ) + J g a i (t,θ))) =
      WithLp.toLp 2 (J g a i (t,θ))
    have hT := tangent_velocity_ends hg hp t θ
    have h₁ := J_first hg a i t θ
    ext j
    fin_cases j <;> simp [normalPart,hT.1,hT.2,h₁.1,h₁.2]

theorem normal_final (hg : Planar.Admissible g.seed g.speed g.c g.E)
    (hi : 1 ≤ i) (hL : i ≤ L) (t : ℝ) :
    NormalSolve g t (fun θ => xxSum (Planar.coefficients g L) i (t,θ))
      (fun θ => toSpace (dx ((Planar.coefficients g L).U (i+1)) (t,θ))) := by
  cases i with
  | zero => omega
  | succ n =>
    obtain ⟨_,_,_,he⟩ := step_sums g n L hL
    rw [he,oscillation_stable g hL (le_refl (n+1+1))]
    simp only [Planar.coefficients,Function.update_self]
    exact normal_step hg (coefficients_step_profiles hg n)
      (coefficients_levelData hg univ n).oscillation t

end IndependentInverse.Recursion
