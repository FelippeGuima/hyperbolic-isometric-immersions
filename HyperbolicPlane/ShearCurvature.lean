import HyperbolicPlane.Gauss

/-! Intrinsic curvature of the rescaled target metric in §5.1. -/
noncomputable section
open scoped ContDiff
namespace HyperbolicPlane.Gauss

/-- A two-dimensional metric with one translation-invariant coordinate. -/
def stationary (e h g : ℝ → ℝ) : Metric := fun i j p =>
  ![![e p.1,h p.1],![h p.1,g p.1]] i j

private theorem pull_derivative {f : ℝ → ℝ} (hf : Differentiable ℝ f) (i : Fin 2) (p : Plane) :
    partialD i (fun z : Plane => f z.1) p = if i = 0 then deriv f p.1 else 0 := by
  have h := ((hf p.1).hasDerivAt.comp_hasFDerivAt p (hasFDerivAt_fst (𝕜 := ℝ))).fderiv
  simp only [Function.comp_def] at h
  by_cases hi : i = 0 <;> simp [partialD, hi, h]

/-- When det g = g₁₁, the derivative of the off-diagonal entry cancels from R₀₁₀₁. -/
theorem stationary_curvature {e h g : ℝ → ℝ} (he : Differentiable ℝ e)
    (hh : Differentiable ℝ h) (hg : Differentiable ℝ g) (hgg : Differentiable ℝ (deriv g))
    (hd : ∀ t, e t * g t - h t ^ 2 = g t) (p : Plane) (hn : g p.1 ≠ 0) :
    curvatureNumerator (stationary e h g) p =
      -(deriv (deriv g) p.1) / 2 + (deriv g p.1)^2/(4 * g p.1) := by
  let m := stationary e h g
  have d (i j k : Fin 2) : partialD i (m j k) =
      fun z => if i = 0 then ![![deriv e z.1,deriv h z.1],![deriv h z.1,deriv g z.1]] j k else 0 := by
    funext z
    fin_cases j <;> fin_cases k
    · exact pull_derivative he i z
    · exact pull_derivative hh i z
    · exact pull_derivative hh i z
    · exact pull_derivative hg i z
  have l110 : lower m 1 1 0 = fun z => -(deriv g z.1)/2 := by
    funext z; simp [lower, d]
  have l010 : lower m 0 1 0 = 0 := by funext z; simp [lower, d]
  have l000 (z : Plane) : lower m 0 0 0 z = deriv e z.1/2 := by simp [lower, d]
  have l001 (z : Plane) : lower m 0 0 1 z = deriv h z.1 := by simp [lower, d]
  have l111 (z : Plane) : lower m 1 1 1 z = 0 := by simp [lower, d]
  have l011 (z : Plane) : lower m 0 1 1 z = deriv g z.1/2 := by simp [lower, d]
  have ddet := (((he p.1).hasDerivAt.mul (hg p.1).hasDerivAt).sub ((hh p.1).hasDerivAt.pow 2))
  have heq : e * g - h ^ 2 = g := funext hd
  rw [heq] at ddet
  have hdet' := ddet.unique (hg p.1).hasDerivAt
  have d110 : partialD 0 (lower m 1 1 0) p = -deriv (deriv g) p.1/2 := by
    rw [l110]
    calc
      _ = deriv (fun t => -(deriv g t)/2) p.1 := pull_derivative (hgg.neg.div_const 2) 0 p
      _ = _ := ((hgg p.1).hasDerivAt.neg.div_const 2).deriv
  have hm : det m p = g p.1 := hd p.1
  change curvatureNumerator m p = _
  rw [curvatureNumerator, d110, l010, l000, l001, l110, l111, l011]
  simp [partialD, raisedPair, raise, hm, m, stationary]
  field_simp [hn]
  linear_combination 4 * (deriv g p.1) * hdet'

/-- The actual metric in coordinates y=μx, with an arbitrary smooth shear rate β'. -/
def scaledShear (b : ℝ → ℝ) (μ : ℝ) : Metric :=
  stationary (fun t => 1 + Real.cosh t ^ 2 * b t ^ 2)
    (fun t => Real.cosh t ^ 2 * b t / μ) (fun t => Real.cosh t ^ 2 / μ^2)

theorem scaledShear_det (b : ℝ → ℝ) {μ : ℝ} (hμ : μ ≠ 0) (p : Plane) :
    det (scaledShear b μ) p = Real.cosh p.1 ^ 2 / μ^2 := by
  change (1 + _ * _) * (_ / _) - (_ * _ / _)^2 = _
  field_simp
  ring

/-- The scaled target has Gaussian curvature −1 on every frequency interval. -/
theorem scaledShear_curvature (b : ℝ → ℝ) (hb : Differentiable ℝ b)
    {μ : ℝ} (hμ : μ ≠ 0) (p : Plane) :
    curvatureNumerator (scaledShear b μ) p = -det (scaledShear b μ) p := by
  let g := fun t : ℝ => Real.cosh t^2 / μ^2
  have dg (t : ℝ) : HasDerivAt g (2*Real.cosh t*Real.sinh t/μ^2) t := by
    simpa [g] using (((Real.hasDerivAt_cosh t).pow 2).div_const (μ^2))
  have deq : deriv g = fun t => 2*Real.cosh t*Real.sinh t/μ^2 := funext fun t => (dg t).deriv
  have ddg (t : ℝ) : HasDerivAt (deriv g) ((2*Real.sinh t*Real.sinh t+2*Real.cosh t*Real.cosh t)/μ^2) t := by
    rw [deq]
    exact ((((Real.hasDerivAt_cosh t).const_mul 2).mul (Real.hasDerivAt_sinh t)).div_const (μ^2))
  change curvatureNumerator (stationary _ _ g) p = _
  rw [stationary_curvature (e := fun t => 1 + Real.cosh t^2 * b t^2)
    (h := fun t => Real.cosh t^2 * b t / μ) (by fun_prop) (by fun_prop) (fun t => (dg t).differentiableAt)
    (fun t => (ddg t).differentiableAt) (fun t => scaledShear_det b hμ (t,0))
    p (div_ne_zero (pow_ne_zero _ (Real.cosh_pos _).ne') (pow_ne_zero _ hμ)), scaledShear_det b hμ,
    (ddg p.1).deriv, (dg p.1).deriv]
  dsimp [g]
  field_simp [hμ, (Real.cosh_pos p.1).ne']
  ring

end HyperbolicPlane.Gauss
