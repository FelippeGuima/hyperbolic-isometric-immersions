import HyperbolicPlane.Seed
import HyperbolicPlane.Pairings
import HyperbolicPlane.Transport

/-! Uniform nonsingularity of the curvature Gram matrix in the recursive profile construction. -/
noncomputable section
open scoped ContDiff
namespace HyperbolicPlane.Profiles

/-- The minor from the rotating last two coordinates is the radicand itself. -/
theorem rotating_seed_minor (s : Seed) (c t : ℝ) :
    seedY s c t 2 * deriv (seedY s c) t 3 - seedY s c t 3 * deriv (seedY s c) t 2 =
      1 - s.b^2 - (1-c^2/Real.cosh t^2)*(s.p₀*Real.arctan t)^2 := by
  let R := fun t : ℝ => 1 - s.b^2 - (1 - c^2/Real.cosh t^2)*(s.p₀*Real.arctan t)^2
  let σ := fun t => Real.sqrt (R t)
  have hR : ContDiff ℝ ∞ R := contDiff_const.sub
    ((contDiff_const.sub (contDiff_const.div (Real.contDiff_cosh.pow 2)
      (fun u => pow_ne_zero 2 (Real.cosh_pos u).ne'))).mul ((contDiff_const.mul Real.contDiff_arctan).pow 2))
  have hσ : HasDerivAt σ (deriv σ t) t :=
    ((hR.sqrt (fun u => (radicand_pos s c u).ne')).differentiable (by simp) t).hasDerivAt
  have hY := ((seedY_smooth s c).differentiable (by simp) t).hasDerivAt
  have h₂ := (hasDerivAt_pi.mp hY 2).unique (hσ.mul (Real.hasDerivAt_cos t))
  have h₃ := (hasDerivAt_pi.mp hY 3).unique (hσ.mul (Real.hasDerivAt_sin t))
  change deriv (seedY s c) t 2 = _ at h₂
  change deriv (seedY s c) t 3 = _ at h₃
  rw [h₂,h₃]
  change σ t * Real.cos t * _ - σ t * Real.sin t * _ = R t
  have hsq : σ t ^ 2 = R t := Real.sq_sqrt (radicand_pos s c t).le
  linear_combination (σ t)^2 * Real.sin_sq_add_cos_sq t + hsq

/-- The determinant used to solve for T is bounded below independently of the time and
translation speed. The positive root margin is chosen before c and t. -/
theorem gramPair_curvature_uniform (s : Seed) : ∃ δ > (0:ℝ), ∀ c t : ℝ,
    δ ≤ (gramPair (seedY s c t) (deriv (seedY s c) t)).det := by
  obtain ⟨δ,hδ,hmargin⟩ := s.root_margin
  refine ⟨δ^2,sq_pos_of_pos hδ,fun c t => ?_⟩
  have hlow : δ ≤ 1 - s.b^2 - (1-c^2/Real.cosh t^2)*(s.p₀*Real.arctan t)^2 := by
    nlinarith [hmargin t, mul_nonneg (div_nonneg (sq_nonneg c) (sq_nonneg (Real.cosh t)))
      (sq_nonneg (s.p₀*Real.arctan t))]
  rw [gramPair_det, rotating_seed_minor]
  exact (pow_le_pow_left₀ hδ.le hlow 2).trans (le_add_of_nonneg_left (by positivity))

end HyperbolicPlane.Profiles
