import HyperbolicSpace.Definitions

/- The shared definitions for this module are in HyperbolicSpace.Definitions. -/

/-! Fermi parallels in §1. We compare the lengths of C¹ paths in the given
metric. Both coordinate differences are bounded by length and the central
geodesic and its normal lines attain their respective lower bounds. -/

noncomputable section
open HyperbolicPlane
open scoped ContDiff
namespace Manuscript.Fermi

theorem speed_eq (t x : ℝ → ℝ) (u : ℝ) :
    speed t x u = Real.sqrt ((deriv t u)^2 + (Real.cosh (t u) * deriv x u)^2) := by
  unfold speed fermiMetric
  dsimp only
  congr 1
  ring

variable {t x : ℝ → ℝ} {a b : ℝ}

theorem speed_continuous (ht : ContDiff ℝ 1 t) (hx : ContDiff ℝ 1 x) :
    Continuous (speed t x) := by
  simp_rw [funext (speed_eq t x)]
  exact (((ht.continuous_deriv le_rfl).pow 2).add
    (((Real.continuous_cosh.comp ht.continuous).mul (hx.continuous_deriv le_rfl)).pow 2)).sqrt

private theorem diff_le_integral {f g : ℝ → ℝ} (hf : ContDiff ℝ 1 f) (hg : Continuous g)
    (hab : a ≤ b) (hle : ∀ u, |deriv f u| ≤ g u) :
    |f b - f a| ≤ ∫ u in a..b, g u := by
  have hd := hf.continuous_deriv le_rfl
  rw [← intervalIntegral.integral_deriv_eq_sub (fun u _ => hf.differentiable le_rfl u)
    (hd.intervalIntegrable _ _)]
  exact (intervalIntegral.abs_integral_le_integral_abs hab).trans
    (intervalIntegral.integral_mono_on hab (hd.abs.intervalIntegrable _ _)
      (hg.intervalIntegrable _ _) (fun u _ => hle u))

theorem radial_lower (ht : ContDiff ℝ 1 t) (hx : ContDiff ℝ 1 x) (hab : a ≤ b) :
    |t b - t a| ≤ arcLength t x a b := by
  apply diff_le_integral ht (speed_continuous ht hx) hab
  intro u
  rw [speed_eq, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))

theorem horizontal_lower (ht : ContDiff ℝ 1 t) (hx : ContDiff ℝ 1 x) (hab : a ≤ b) :
    |x b - x a| ≤ arcLength t x a b := by
  apply diff_le_integral hx (speed_continuous ht hx) hab
  intro u
  rw [speed_eq, ← Real.sqrt_sq_eq_abs, mul_pow]
  apply Real.sqrt_le_sqrt
  exact (le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ (Real.one_le_cosh _))).trans
    (le_add_of_nonneg_left (sq_nonneg _))

theorem radial_length (x₀ s t : ℝ) :
    arcLength (fun u => s + u * (t-s)) (fun _ => x₀) 0 1 = |t-s| := by
  have h (u : ℝ) : deriv (fun u => s + u * (t-s)) u = t-s := by
    simp
  simp [arcLength,speed_eq,h,Real.sqrt_sq_eq_abs]

theorem parallel_speed (t x₀ u : ℝ) :
    speed (fun _ => t) (fun s => x₀+s) u = Real.cosh t := by
  have hd : deriv (fun s => x₀+s) u = 1 := ((hasDerivAt_id' u).const_add x₀).deriv
  simp [speed_eq, hd, Real.sqrt_sq (Real.cosh_pos t).le]

theorem parallel_length (t x₀ : ℝ) :
    arcLength (fun _ => t) (fun s => x₀+s) 0 1 = Real.cosh t := by
  simp [arcLength,parallel_speed]

theorem central_unit_segment (x₀ : ℝ) :
    arcLength (fun _ => 0) (fun s => x₀+s) 0 1 = 1 := by
  rw [parallel_length,Real.cosh_zero]

theorem central_minimizes (ht : ContDiff ℝ 1 t) (hx : ContDiff ℝ 1 x)
    (x₀ : ℝ) (h₀ : x 0 = x₀) (h₁ : x 1 = x₀+1) :
    arcLength (fun _ => 0) (fun s => x₀+s) 0 1 ≤ arcLength t x 0 1 := by
  rw [central_unit_segment]
  simpa [h₀,h₁] using horizontal_lower ht hx zero_le_one

theorem radial_minimizes (ht : ContDiff ℝ 1 t) (hx : ContDiff ℝ 1 x)
    (h₀ : t 0 = 0) :
    arcLength (fun u => 0 + u * (t 1 - 0)) (fun _ => x 1) 0 1 ≤ arcLength t x 0 1 := by
  rw [radial_length]
  simpa only [h₀] using radial_lower ht hx zero_le_one

end Manuscript.Fermi
