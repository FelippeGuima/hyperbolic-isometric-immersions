import HyperbolicPlane.RealTaylor

/-! The global Taylor remainder with exponential variation of the weight, p. 12. -/
noncomputable section
open Metric
open scoped ContDiff
namespace HyperbolicPlane.Gaussian

theorem real_weight_transport {N : ℕ} (hN : 1 ≤ N) (e : ℝ) {p z : Plane} {R : ℝ}
    (hz : z ∈ closedBall p R) :
    weight N z.1 ^ e ≤ weight N p.1 ^ e * Real.exp (8*R*|e|) := by
  apply weight_rpow_le_mul_exp (z := realPlaneInclusion p) (w := realPlaneInclusion z) hN e
  change max (dist (z.1:ℂ) (p.1:ℂ)) (dist (z.2:ℂ) (p.2:ℂ)) ≤ R
  simpa only [Complex.isometry_ofReal.dist_eq] using (mem_closedBall.mp hz : max (dist z.1 p.1) (dist z.2 p.2) ≤ R)

/-- Taylor remainder immediately before (6.6). The coefficient depends on the
bound for order m+1, with no dependence on the center or frequency. -/
theorem real_taylor_weighted {f : Plane → ℝ} (hf : ContDiff ℝ ∞ f) (m : ℕ) {N : ℕ}
    (hN : 1 ≤ N) {e C : ℝ} (hC : 0 ≤ C)
    (h : ∀ t x, t+x = m+1 → ∀ z : Plane, ‖mixedD t x f z‖ ≤ C * weight N z.1 ^ e)
    (p u : Plane) :
    ‖f u - atPoint (taylorPoly m p (taylorCoefficients m f p)) u‖ ≤
      (C*2^(m+1)) * weight N p.1 ^ e * Real.exp ((8*|e|)*‖u-p‖) * ‖u-p‖^(m+1) := by
  let B := C * (weight N p.1 ^ e * Real.exp (8*‖u-p‖*|e|))
  have hW : 0 < weight N p.1 := by dsimp [weight]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hh (t x : ℕ) (ht : t+x=m+1) (z : Plane) (hz : z ∈ closedBall p ‖u-p‖) : ‖mixedD t x f z‖ ≤ B :=
    (h t x ht z).trans (mul_le_mul_of_nonneg_left (real_weight_transport hN e hz) hC)
  apply (real_taylor_ball hf m p u hB hh).trans_eq
  dsimp [B]
  rw [mul_pow,show 8*‖u-p‖*|e| = (8*|e|)*‖u-p‖ by ring]
  ring

/-- The positive first-derivative hypothesis in Proposition 6.1 guarantees an
exponential bound on the input itself, even with unbounded linear parts. -/
theorem exp_growth_of_first_jet {f : Plane → ℝ} (hf : ContDiff ℝ ∞ f) {N : ℕ}
    (hN : 1 ≤ N) {e C : ℝ} (hC : 0 ≤ C)
    (h : ∀ t x, t+x=1 → ∀ z : Plane, ‖mixedD t x f z‖ ≤ C * weight N z.1 ^ e) :
    ∃ D ≥ (0:ℝ), ∃ k ≥ (0:ℝ), ∀ u, ‖f u‖ ≤ D*Real.exp (k*‖u‖) := by
  let M := 2 * C * weight N 0 ^ e
  have hW : 0 < weight N 0 := by dsimp [weight]; positivity
  have hM : 0 ≤ M := by dsimp [M]; positivity
  refine ⟨‖f 0‖+M,by positivity,8*|e|+1,by positivity,fun u => ?_⟩
  have hd (z : Plane) (hz : z ∈ closedBall (0:Plane) ‖u‖) :
      ‖fderiv ℝ f z‖ ≤ M * Real.exp ((8*|e|)*‖u‖) := by
    have ht := (h 1 0 rfl z).trans (mul_le_mul_of_nonneg_left (real_weight_transport hN e hz) hC)
    have hx := (h 0 1 rfl z).trans (mul_le_mul_of_nonneg_left (real_weight_transport hN e hz) hC)
    apply (plane_operator_bound _).trans
    change ‖(fderiv ℝ f z) (1,0)‖ ≤ _ at ht
    change ‖(fderiv ℝ f z) (0,1)‖ ≤ _ at hx
    simp only [Prod.fst_zero,show 8*‖u‖*|e| = (8*|e|)*‖u‖ by ring] at ht hx
    dsimp only [M]
    linarith
  have hv := (convex_closedBall 0 ‖u‖).norm_image_sub_le_of_norm_fderiv_le
    (fun v _ => hf.differentiable (by simp) v) hd (mem_closedBall_self (norm_nonneg u))
    (show u ∈ closedBall (0:Plane) ‖u‖ by simp)
  rw [sub_zero] at hv
  have hp := (norm_sub_norm_le (f u) (f 0)).trans hv
  rw [show (8*|e|+1)*‖u‖ = (8*|e|)*‖u‖+‖u‖ by ring,Real.exp_add]
  have he := Real.one_le_exp (show 0 ≤ (8*|e|)*‖u‖ by positivity)
  have he' := Real.one_le_exp (norm_nonneg u)
  have hnorm := Real.add_one_le_exp ‖u‖
  have hprod := one_le_mul_of_one_le_of_one_le he he'
  nlinarith only [hp, mul_le_mul_of_nonneg_left (show ‖u‖ ≤ Real.exp ‖u‖ by linarith) (mul_nonneg hM (Real.exp_pos ((8*|e|)*‖u‖)).le),
    mul_le_mul_of_nonneg_left hprod (norm_nonneg (f 0))]

end HyperbolicPlane.Gaussian
