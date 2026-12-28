import HyperbolicPlane.Geometry

/-! The differential of the global Fermi chart (§2) and the final change of coordinates (§7). -/

noncomputable section

namespace HyperbolicPlane

/-- Differential of the upper-sheet parametrization on an arbitrary tangent vector. -/
theorem hyperboloidPoint_fderiv_apply (p v : Plane) :
    fderiv ℝ hyperboloidPoint p v =
      (Real.sinh p.1 * Real.cosh p.2 * v.1 + Real.cosh p.1 * Real.sinh p.2 * v.2,
       Real.sinh p.1 * Real.sinh p.2 * v.1 + Real.cosh p.1 * Real.cosh p.2 * v.2,
       Real.cosh p.1 * v.1) := by
  have ht := hasFDerivAt_fst (𝕜 := ℝ) (p := p)
  have hs := hasFDerivAt_snd (𝕜 := ℝ) (p := p)
  have h := (ht.cosh.mul hs.cosh).prodMk ((ht.cosh.mul hs.sinh).prodMk ht.sinh)
  change HasFDerivAt hyperboloidPoint _ p at h
  rw [h.fderiv]
  simp [mul_comm, mul_left_comm, mul_assoc, add_comm]

/-- The Lorentzian pullback under the parametrization of §2 on two arbitrary tangent vectors. -/
theorem lorentz_hyperboloidPoint_fderiv (p v w : Plane) :
    lorentz (fderiv ℝ hyperboloidPoint p v) (fderiv ℝ hyperboloidPoint p w) =
      fermiMetric p v w := by
  rw [hyperboloidPoint_fderiv_apply, hyperboloidPoint_fderiv_apply]
  unfold lorentz fermiMetric
  dsimp
  linear_combination
    (Real.cosh p.1 ^ 2 * v.2 * w.2 - Real.sinh p.1 ^ 2 * v.1 * w.1) *
      Real.cosh_sq_sub_sinh_sq p.2 + v.1 * w.1 * Real.cosh_sq_sub_sinh_sq p.1

/-- The negative shear subtracts the shear slope from the second tangent coordinate. -/
theorem unshear_fderiv_apply (β b : ℝ → ℝ) (p v : Plane) (hb : HasDerivAt β (b p.1) p.1) :
    fderiv ℝ (unshear β) p v = (v.1, v.2 - b p.1 * v.1) := by
  have ht := hasFDerivAt_fst (𝕜 := ℝ) (p := p)
  have hs := hasFDerivAt_snd (𝕜 := ℝ) (p := p)
  have h := ht.prodMk (hs.sub (hb.comp_hasFDerivAt p ht))
  change HasFDerivAt (unshear β) _ p at h
  rw [h.fderiv]
  simp

/-- A proper analytic realization of the sheared metric gives one in the original Fermi chart. -/
theorem unshear_realization (β b : ℝ → ℝ) (hβ : ∀ t, AnalyticAt ℝ β t)
    (hβ' : ∀ t, HasDerivAt β (b t) t) (F : Surface) (hF : ∀ p, AnalyticAt ℝ F p)
    (he : Topology.IsEmbedding F) (hp : IsProperMap F) (hg : Induces F (shearedMetric b)) :
    (∀ p, AnalyticAt ℝ (F ∘ unshear β) p) ∧ Topology.IsEmbedding (F ∘ unshear β) ∧
    IsProperMap (F ∘ unshear β) ∧ Induces (F ∘ unshear β) fermiMetric := by
  have hu (p : Plane) : AnalyticAt ℝ (unshear β) p :=
    analyticAt_fst.prod (analyticAt_snd.sub ((hβ p.1).comp analyticAt_fst))
  have hc : Continuous β := continuous_iff_continuousAt.mpr fun t => (hβ t).continuousAt
  let e := unshearHomeomorph β hc
  refine ⟨fun p => (hF _).comp (hu p), he.comp e.isEmbedding,
    hp.comp e.isProperMap, ?_⟩
  intro p v w
  rw [fderiv_comp p (hF _).differentiableAt (hu p).differentiableAt]
  simp only [ContinuousLinearMap.comp_apply]
  rw [hg, unshear_fderiv_apply β b p v (hβ' _), unshear_fderiv_apply β b p w (hβ' _)]
  exact unshear_metric β b p v w

/-- A proper analytic realization of the sheared metric gives one in the original Fermi chart. -/
theorem mainStatement_of_sheared (β b : ℝ → ℝ) (hβ : ∀ t, AnalyticAt ℝ β t)
    (hβ' : ∀ t, HasDerivAt β (b t) t) (F : Surface) (hF : ∀ p, AnalyticAt ℝ F p)
    (he : Topology.IsEmbedding F) (hp : IsProperMap F) (hg : Induces F (shearedMetric b)) :
    MainStatement := by
  exact ⟨_, unshear_realization β b hβ hβ' F hF he hp hg⟩

/-- The slope `c p(t)/a(t)²` chosen in §7. -/
def paperShearSlope (c p₀ t : ℝ) : ℝ := c * (p₀ * Real.arctan t) / Real.cosh t ^ 2

/-- The normalized primitive used in the last paragraph of §7. -/
def paperShear (c p₀ t : ℝ) : ℝ := ∫ u in (0 : ℝ)..t, paperShearSlope c p₀ u

private theorem paperShearSlope_continuous (c p₀ : ℝ) : Continuous (paperShearSlope c p₀) :=
  (continuous_const.mul (continuous_const.mul Real.continuous_arctan)).div
    (Real.continuous_cosh.pow 2) fun x => pow_ne_zero _ (Real.cosh_pos x).ne'

/-- FTC applies at every real parameter, including zero and negative upper endpoints. -/
theorem paperShear_hasDerivAt (c p₀ t : ℝ) :
    HasDerivAt (paperShear c p₀) (paperShearSlope c p₀ t) t := by
  have hc := paperShearSlope_continuous c p₀
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
    hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

/-- At a real argument, the principal logarithm defining the complex arctangent avoids its cut. -/
private theorem complexArctan_analyticAt_real (t : ℝ) :
    AnalyticAt ℂ Complex.arctan (t : ℂ) := by
  have hden : 1 - (t : ℂ) * Complex.I ≠ 0 := by
    intro h
    simpa using congrArg Complex.re h
  have hcut : (1 + (t : ℂ) * Complex.I) / (1 - (t : ℂ) * Complex.I) ∈ Complex.slitPlane := by
    by_cases ht : t = 0
    · simp [ht]
    · apply Complex.mem_slitPlane_iff.mpr (Or.inr ?_)
      rw [Complex.div_im]
      simp only [Complex.add_im, Complex.add_re, Complex.sub_re, Complex.sub_im,
        Complex.one_re, Complex.one_im, Complex.mul_I_im, Complex.mul_I_re, Complex.ofReal_re,
        Complex.ofReal_im, neg_zero, add_zero, zero_add, sub_zero, zero_sub, one_mul, mul_one]
      rw [← sub_div]
      exact div_ne_zero (by simpa [sub_neg_eq_add, two_mul] using (mul_ne_zero two_ne_zero ht))
        (Complex.normSq_pos.mpr hden).ne'
  unfold Complex.arctan
  apply AnalyticAt.mul analyticAt_const
  have hratio : AnalyticAt ℂ (fun z : ℂ => (1 + z * Complex.I) / (1 - z * Complex.I)) (t : ℂ) :=
    (analyticAt_const.add (analyticAt_id.mul analyticAt_const)).div
      (analyticAt_const.sub (analyticAt_id.mul analyticAt_const)) hden
  exact hratio.clog hcut

/-- The primitive from §7 is analytic. A local holomorphic primitive on a disk restricts to
its real interval integral up to the value at the center. -/
theorem paperShear_analyticAt (c p₀ t : ℝ) : AnalyticAt ℝ (paperShear c p₀) t := by
  let f (z : ℂ) := (c : ℂ) * ((p₀ : ℂ) * Complex.arctan z) / Complex.cosh z ^ 2
  have hreal (x : ℝ) : f (x : ℂ) = (paperShearSlope c p₀ x : ℂ) := by
    simp [f, paperShearSlope]
  have ha : AnalyticAt ℂ f (t : ℂ) := by
    refine (analyticAt_const.mul (analyticAt_const.mul (complexArctan_analyticAt_real t))).div
      (Complex.analyticAt_cosh.pow 2) ?_
    rw [← Complex.ofReal_cosh]
    exact pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (Real.cosh_pos _).ne')
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp ha.eventually_analyticAt
  have hd : DifferentiableOn ℂ f (Metric.ball (t : ℂ) r) :=
    fun z hz => (hball hz).differentiableAt.differentiableWithinAt
  let W (z : ℂ) := Complex.wedgeIntegral (t : ℂ) z f
  have hw : DifferentiableOn ℂ W (Metric.ball (t : ℂ) r) := fun z hz =>
    (hd.isConservativeOn.hasDerivAt_wedgeIntegral hd.continuousOn hz).differentiableAt.differentiableWithinAt
  have hwa := (hw.analyticAt (Metric.ball_mem_nhds _ hr)).re_ofReal
  have hc := paperShearSlope_continuous c p₀
  have hwreal (x : ℝ) : W (x : ℂ) = ((∫ u in t..x, paperShearSlope c p₀ u : ℝ) : ℂ) := by
    simp only [W, Complex.wedgeIntegral, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_zero, zero_mul,
      add_zero, intervalIntegral.integral_same, smul_zero]
    simp_rw [hreal]
    exact Complex.ofRealCLM.intervalIntegral_comp_comm (hc.intervalIntegrable t x)
  apply (analyticAt_const.add hwa).congr
  exact Filter.Eventually.of_forall fun x => by
    change paperShear c p₀ t + (W (x : ℂ)).re = paperShear c p₀ x
    rw [hwreal, Complex.ofReal_re]
    exact intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 t)
      (hc.intervalIntegrable t x)

/-- With the slope from §7, realizing the sheared metric suffices to finish the main theorem. -/
theorem mainStatement_of_paperShear (c p₀ : ℝ) (F : Surface) (hF : ∀ p, AnalyticAt ℝ F p)
    (he : Topology.IsEmbedding F) (hp : IsProperMap F)
    (hg : Induces F (shearedMetric (paperShearSlope c p₀))) : MainStatement :=
  mainStatement_of_sheared _ _ (paperShear_analyticAt c p₀) (paperShear_hasDerivAt c p₀)
    F hF he hp hg

end HyperbolicPlane
