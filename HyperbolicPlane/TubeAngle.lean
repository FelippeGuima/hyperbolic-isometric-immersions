import HyperbolicPlane.SeedMargins

/-! Transversality of the normal planes to the translating cylinder at the two ends (§4). -/
noncomputable section
namespace HyperbolicPlane.Profiles

/-- Component of C orthogonal to Y, in the paper's Euclidean scalar product. -/
def perpendicularCurvature (s : Seed) (c t : ℝ) : V 4 :=
  let Y := seedY s c t
  let C := deriv (seedY s c) t
  C - (dot Y C / dot Y Y) • Y

/-- The first coordinate of C_perp has the signed formula in (4.2). -/
theorem perpendicularCurvature_first (s : Seed) (c t : ℝ) :
    perpendicularCurvature s c t 0 =
      (s.p₀/(1+t^2) + c^2*(s.p₀*Real.arctan t)^3*Real.sinh t/(Real.cosh t)^3) /
        dot (seedY s c t) (seedY s c t) := by
  let Y := seedY s c
  let C := deriv Y t
  let p := fun t => s.p₀ * Real.arctan t
  let a := Real.cosh
  let dp := s.p₀ * (1/(1+t^2))
  let dq := (dp * a t - Real.sinh t * p t)/(a t)^2
  have hat : a t ≠ 0 := (Real.cosh_pos t).ne'
  have hp : HasDerivAt p dp t := (Real.hasDerivAt_arctan t).const_mul _
  have hq : HasDerivAt (fun t => p t / a t) dq t := by
    convert hp.div (Real.hasDerivAt_cosh t) hat using 1; dsimp [dq]; ring
  have hY : HasDerivAt Y C t := ((seedY_smooth s c).differentiable (by simp) t).hasDerivAt
  have hC : C 0 = dp := (hasDerivAt_pi.mp hY 0).unique hp
  have hnorm (u : ℝ) : dot (Y u) (Y u) = 1+c^2*(p u/a u)^2 := by
    rw [seedY_self]; dsimp [p,a]; ring
  have hd := (dot_hasDeriv hY hY)
  rw [funext hnorm] at hd
  have hd' := hd.unique (((hq.pow 2).const_mul (c^2)).const_add 1)
  have hcomm : dot C (Y t) = dot (Y t) C := by simp [dot, mul_comm]
  rw [hcomm] at hd'
  have hpair : dot (Y t) C = c^2*(p t/a t)*dq := by linarith only [hd']
  have hden : dot (Y t) (Y t) ≠ 0 := by rw [hnorm]; positivity
  change C 0 - (dot (Y t) C / dot (Y t) (Y t)) * p t =
    (s.p₀/(1+t^2) + c^2*(p t)^3*Real.sinh t/(a t)^3)/dot (Y t) (Y t)
  apply (eq_div_iff hden).2
  rw [sub_mul, show dot (Y t) C / dot (Y t) (Y t) * p t * dot (Y t) (Y t) = dot (Y t) C * p t by field_simp]
  rw [hnorm, hC, hpair]
  dsimp [dq,dp]
  field_simp [hat]; ring

/-- Uniform lower bound in (4.2), valid at t=0 and on both ends of the cylinder. -/
theorem perpendicularCurvature_lower (s : Seed) (c t : ℝ) :
    s.p₀/(1+t^2) / dot (seedY s c t) (seedY s c t) ≤ perpendicularCurvature s c t 0 := by
  rw [perpendicularCurvature_first]
  apply div_le_div_of_nonneg_right
  · apply le_add_of_nonneg_right
    apply div_nonneg _ (pow_nonneg (Real.cosh_pos t).le _)
    rw [mul_assoc]
    apply mul_nonneg (sq_nonneg c)
    by_cases h : 0 ≤ t
    · exact mul_nonneg (pow_nonneg (mul_nonneg s.p_pos.le (Real.arctan_nonneg.mpr h)) _) (Real.sinh_nonneg_iff.mpr h)
    · apply mul_nonneg_of_nonpos_of_nonpos
      · have har : Real.arctan t ≤ 0 := by
          simpa using Real.arctan_nonneg.mpr (neg_nonneg.mpr (le_of_not_ge h))
        rw [pow_succ]
        exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (mul_nonpos_of_nonneg_of_nonpos s.p_pos.le har)
      · exact Real.sinh_nonpos_iff.mpr (le_of_not_ge h)
  · rw [seedY_self]; positivity

end HyperbolicPlane.Profiles
