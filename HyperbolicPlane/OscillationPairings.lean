import HyperbolicPlane.ProfileRegularity
import HyperbolicPlane.SeedMargins

/-! The three equations for U_(i+1) in (3.12), including its slow derivative. -/
noncomputable section
open scoped ContDiff Interval
namespace HyperbolicPlane.Profiles.CollarRecursion

private theorem slice_time {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {F : Plane → X}
    (hF : ContDiff ℝ ∞ F) (t u : ℝ) : HasDerivAt (fun s => F (s,u)) (dt F (t,u)) t :=
  ((hF.differentiable (by simp) (t,u)).hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_id t).prodMk (hasDerivAt_const t u)))

private theorem slice_angle {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {F : Plane → X}
    (hF : ContDiff ℝ ∞ F) (t u : ℝ) : HasDerivAt (fun s => F (t,s)) (dx F (t,u)) u :=
  ((hF.differentiable (by simp) (t,u)).hasFDerivAt.comp_hasDerivAt u
    ((hasDerivAt_const u t).prodMk (hasDerivAt_id u)))

private def pairing (v : V 4) : V 4 →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
  { toFun := dot v
    map_add' := by intro x y; simp [dot, mul_add, Finset.sum_add_distrib]
    map_smul' := by intro r x; simp [dot, Finset.mul_sum, mul_left_comm] }

private theorem primitive_annihilated (v : V 4) {f : ℝ → V 4}
    (hc : Continuous f) (hz : ∀ u, dot v (f u) = 0) (u : ℝ) : dot v (primitive f u) = 0 := by
  let B : ℝ → V 4 := fun x => ∫ y in (0:ℝ)..x, f y
  have hB : Continuous B := continuous_iff_continuousAt.mpr fun x =>
    (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable ..)
      (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt : HasDerivAt B (f x) x).continuousAt
  have he (x : ℝ) : pairing v (B x) = 0 := by
    rw [show pairing v (B x) = ∫ y in (0:ℝ)..x, dot v (f y) from
      ((pairing v).intervalIntegral_comp_comm (hc.intervalIntegrable ..)).symm]
    simp_rw [hz]
    simp
  change pairing v (B u - mean B) = 0
  rw [map_sub, he, ← mean_linear _ hB, funext he, mean_const, sub_self]

/-- The position of the first oscillation lies in the full transported normal plane. -/
theorem first_profile_normal (g : Geometry) (hg : Admissible g.seed g.speed g.c g.E)
    (n : ℕ) (t u : ℝ) : let U := (coefficients g n).U 1 (t,u)
    dot (seedY g.seed g.c t) U = 0 ∧ dot (deriv (seedY g.seed g.c) t) U = 0 := by
  have hc : Continuous (fun x => velocity g t x - projectedV g t) :=
    ((velocity_smoothProfile hg).smooth.continuous.comp (continuous_const.prodMk continuous_id)).sub continuous_const
  let f := fun x => velocity g t x - projectedV g t
  have hu : (coefficients g n).U 1 (t,u) = primitive f u := congrFun (coeff_U_one g n) (t,u)
  dsimp only
  rw [hu]
  exact ⟨primitive_annihilated _ hc (fun x => (first_forcing_orthogonal hg t x).1) u,
    primitive_annihilated _ hc (fun x => (first_forcing_orthogonal hg t x).2) u⟩

/-- Degree one starts the nonconstant tt equation, and its fast velocity is exactly X. -/
theorem first_velocity_pairings (g : Geometry) (hg : Admissible g.seed g.speed g.c g.E)
    (n : ℕ) (t u : ℝ) : let U := (coefficients g n).U 1
    dot (seedY g.seed g.c t) (dt U (t,u)) = 0 ∧ g.c • e₁ + dx U (t,u) = fullX g t u := by
  let Y := seedY g.seed g.c
  let U := (coefficients g n).U 1
  have hu (s v : ℝ) : U (s,v) = primitive (fun v => velocity g s v - projectedV g s) v :=
    congrFun (coeff_U_one g n) (s,v)
  have hU := ((coefficients_regular hg n).osc 1).smooth
  have hf (s : ℝ) : Continuous (fun v => velocity g s v - projectedV g s) :=
    ((velocity_smoothProfile hg).smooth.continuous.comp (continuous_const.prodMk continuous_id)).sub continuous_const
  have hYU (s : ℝ) : dot (Y s) (U (s,u)) = 0 := by
    exact (first_profile_normal g hg n s u).1
  have hCU : dot (deriv Y t) (U (t,u)) = 0 := by
    exact (first_profile_normal g hg n t u).2
  constructor
  · have hy : HasDerivAt Y (deriv Y t) t := ((seedY_smooth _ _).differentiable (by simp) t).hasDerivAt
    have hder := dot_hasDeriv hy (slice_time hU t u)
    change HasDerivAt (fun s => dot (Y s) (U (s,u))) (dot (deriv Y t) (U (t,u)) + dot (Y t) (dt U (t,u))) t at hder
    rw [funext hYU,hCU,zero_add] at hder
    exact hder.unique (hasDerivAt_const t 0)
  · have hder := slice_angle hU t u
    change HasDerivAt (fun v => U (t,v)) (dx U (t,u)) u at hder
    rw [funext (hu t)] at hder
    have hx := hder.unique (primitive_hasDerivAt (hf t) u)
    change g.c • e₁ + dx U (t,u) = _
    rw [hx,fullX,splitD]; abel

/-- The tangential solve and the projected primitive enforce all three metric pairings for
one step of the paper's actual recursion. -/
theorem oscillation_pairings (g : Geometry) (hg : Admissible g.seed g.speed g.c g.E)
    (b : Coefficients) (i : ℕ) (hpr : StepProfiles g b i)
    (d : OscillationData Set.univ g b i) (t u : ℝ) :
    let U := nextOscillation g b i
    dot (seedY g.seed g.c t) (dx U (t,u)) = h g b i (t,u) ∧
    dot (seedY g.seed g.c t) (dt U (t,u)) = k₀ b i (t,u) ∧
    dot (fullX g t u) (dx U (t,u)) = -xxSum b i (t,u)/2 := by
  let Y := seedY g.seed g.c
  let C := deriv Y
  let U := nextOscillation g b i
  let P := fun p : Plane => primitive (fun v => h g b i (p.1,v)) p.2
  let A := fun p : Plane => primitive (fun v => J g b i (p.1,v)) p.2
  have hP : SmoothProfile P := hpr.mixed.primitive (fun s => d.mixedMean s trivial)
  have hA : SmoothProfile A := hpr.normal.primitive (fun s => d.normalMean s trivial)
  have hU : ContDiff ℝ ∞ U := hpr.tangent.smooth.add hA.smooth
  have hJ (s v : ℝ) :
      dot (Y s) (J g b i (s,v)) = 0 ∧ dot (C s) (J g b i (s,v)) = 0 ∧
        dot (fullX g s v) (J g b i (s,v)) = q g b i (s,v) := normal_correction_pairings hg s v _ _
  obtain ⟨δ,hδ,hmargin⟩ := gramPair_curvature_uniform g.seed
  have hT (s v : ℝ) : dot (Y s) (T g b i (s,v)) = P (s,v) ∧
      dot (C s) (T g b i (s,v)) = deriv (fun r => P (r,v)) s - k₀ b i (s,v) :=
    dualCombination_pairings _ _ _ _ (lt_of_lt_of_le hδ (hmargin g.c s)).ne'
  have hYU (s v : ℝ) : dot (Y s) (U (s,v)) = P (s,v) := by
    change pairing (Y s) (T g b i (s,v) + A (s,v)) = _
    rw [map_add, show pairing (Y s) (T g b i (s,v)) = _ from (hT s v).1,
      show pairing (Y s) (A (s,v)) = 0 from primitive_annihilated _ (d.normal s trivial).continuous (fun x => (hJ s x).1) v,
      add_zero]
  have hCU : dot (C t) (U (t,u)) = deriv (fun r => P (r,u)) t - k₀ b i (t,u) := by
    change pairing (C t) (T g b i (t,u) + A (t,u)) = _
    rw [map_add, show pairing (C t) (T g b i (t,u)) = _ from (hT t u).2,
      show pairing (C t) (A (t,u)) = 0 from primitive_annihilated _ (d.normal t trivial).continuous (fun x => (hJ t x).2.1) u,
      add_zero]
  refine ⟨?_, ?_, ?_⟩
  · have hder := (pairing (Y t)).hasFDerivAt.comp_hasDerivAt u (slice_angle hU t u)
    change HasDerivAt (fun v => dot (Y t) (U (t,v))) (dot (Y t) (dx U (t,u))) u at hder
    rw [funext (hYU t)] at hder
    exact hder.unique (primitive_hasDerivAt (d.mixed t trivial).continuous u)
  · have hy : HasDerivAt Y (C t) t := ((seedY_smooth _ _).differentiable (by simp) t).hasDerivAt
    have hder := dot_hasDeriv hy (slice_time hU t u)
    rw [funext (fun s => hYU s u)] at hder
    have he := hder.deriv
    change deriv (fun r => P (r,u)) t = dot (C t) (U (t,u)) + dot (Y t) (dt U (t,u)) at he
    rw [hCU] at he
    linarith only [he]
  · have hsum := (slice_angle hpr.tangent.smooth t u).add (primitive_hasDerivAt (d.normal t trivial).continuous u)
    have he : dx U (t,u) = dx (T g b i) (t,u) + J g b i (t,u) := (slice_angle hU t u).unique hsum
    change pairing (fullX g t u) (dx U (t,u)) = _
    rw [he,map_add, show pairing (fullX g t u) (J g b i (t,u)) = _ from (hJ t u).2.2]
    change dot (fullX g t u) _ + (-xxSum b i (t,u)/2 - dot (fullX g t u) _) = _
    ring

theorem coefficients_step_pairings (g : Geometry) (hg : Admissible g.seed g.speed g.c g.E) (n : ℕ) (t u : ℝ) :
    let i := n+1
    let b := withSlow g (coefficients g n) i
    let U := (coefficients g (n+1)).U (i+1)
    dot (seedY g.seed g.c t) (dx U (t,u)) = h g b i (t,u) ∧
    dot (seedY g.seed g.c t) (dt U (t,u)) = k₀ b i (t,u) ∧
    dot (fullX g t u) (dx U (t,u)) = -xxSum b i (t,u)/2 := by
  simp only [coefficients,Function.update_self]
  exact oscillation_pairings g hg _ (n+1) (coefficients_step_profiles hg n)
    (coefficients_levelData hg Set.univ n).oscillation t u

end HyperbolicPlane.Profiles.CollarRecursion
