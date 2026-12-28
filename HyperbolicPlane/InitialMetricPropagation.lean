import HyperbolicPlane.NewtonStep
import HyperbolicPlane.SmoothingEstimate

/-! Propagation from the real plane used to prove the Gaussian initial defect (6.7).
A quadratic holomorphic barrier on a half-disk replaces matching the Taylor
coefficients of the two metrics. -/

noncomputable section
open Metric Set Complex
namespace HyperbolicPlane

/-- If the exponent of the real-axis bound is `D-4s` and the exponent
of the coarse bound is `D`, the exponent at `I` is at most `D-s`. -/
theorem halfDisk_weighted_bound {f : ℂ → ℂ} {C W D s : ℝ}
    (hC : 0 ≤ C) (hW : 1 ≤ W) (hs : 0 ≤ s)
    (hf : AnalyticOnNhd ℂ f (closedBall 0 2))
    (hbig : ∀ w ∈ closedBall 0 2, ‖f w‖ ≤ C * W ^ D)
    (hsmall : ∀ x : ℝ, |x| ≤ 2 → ‖f x‖ ≤ C * W ^ (D-4*s)) :
    ‖f I‖ ≤ C * W ^ (D-s) := by
  let U := {w : ℂ | ‖w‖ < 2 ∧ 0 < w.im}
  let φ := fun w : ℂ => 1 - w^2/4 + I*w
  let gain := 4*s*Real.log W
  have hgain : 0 ≤ gain := mul_nonneg (by positivity) (Real.log_nonneg hW)
  let g := fun w : ℂ => f w * Complex.exp ((gain : ℂ) * φ w)
  have hopen : IsOpen U := (isOpen_lt continuous_norm continuous_const).inter
    (isOpen_lt continuous_const continuous_im)
  have hsubset : U ⊆ ball 0 2 := fun w hw => by simpa using hw.1
  have hcl : closure U ⊆ closedBall 0 2 := closure_minimal
    (hsubset.trans ball_subset_closedBall) isClosed_closedBall
  have him : closure U ⊆ {w : ℂ | 0 ≤ w.im} := closure_minimal
    (fun w hw => hw.2.le) (isClosed_le continuous_const continuous_im)
  have hg (w : ℂ) (hw : w ∈ closure U) : DifferentiableAt ℂ g w := by
    apply (hf w (hcl hw)).differentiableAt.mul
    apply DifferentiableAt.cexp
    dsimp [φ]
    fun_prop
  have hd : DiffContOnCl ℂ g U :=
    ⟨fun w hw => (hg w (subset_closure hw)).differentiableWithinAt,
     fun w hw => (hg w hw).continuousAt.continuousWithinAt⟩
  have hφ (w : ℂ) : (φ w).re = 1 - (w.re^2-w.im^2)/4 - w.im := by
    simp [φ,pow_two,Complex.mul_re,Complex.div_ofNat_re]; ring
  have he (w : ℂ) : ‖g w‖ = ‖f w‖ * Real.exp (gain * (φ w).re) := by
    simp [g,Complex.norm_exp]
  have hbound (w : ℂ) (hw : w ∈ frontier U) : ‖g w‖ ≤ C * W ^ D := by
    have hc := frontier_subset_closure hw
    have hwball := hcl hc
    have hnorm : ‖w‖ ≤ 2 := by simpa using hwball
    have hi : 0 ≤ w.im := him hc
    have hnot : w ∉ U := by simpa only [hopen.interior_eq] using hw.2
    rw [he]
    by_cases hzero : w.im = 0
    · have hre : (w.re : ℂ) = w := Complex.ext rfl (by simpa using hzero.symm)
      have hwr : |w.re| ≤ 2 := (abs_re_le_norm w).trans hnorm
      have hreal := hsmall w.re hwr
      rw [hre] at hreal
      have hp : (φ w).re ≤ 1 := by rw [hφ,hzero]; nlinarith [sq_nonneg w.re]
      have he' := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hp hgain)
      apply (mul_le_mul hreal he' (Real.exp_pos _).le (by positivity)).trans_eq
      rw [mul_one,show Real.exp gain = W ^ (4*s) by
        rw [Real.rpow_def_of_pos (by linarith : 0 < W)]; dsimp [gain]; ring_nf,
        mul_assoc,← Real.rpow_add (by linarith : 0 < W)]
      ring_nf
    · have h2 : ‖w‖ = 2 := le_antisymm hnorm (le_of_not_gt fun hlt =>
        hnot ⟨hlt,lt_of_le_of_ne hi (Ne.symm hzero)⟩)
      have hsq := Complex.sq_norm w
      rw [h2] at hsq
      have hreim := Complex.normSq_apply w
      have hi2 := (Complex.im_le_norm w).trans hnorm
      have hp : (φ w).re ≤ 0 := by
        rw [hφ]; nlinarith [mul_nonneg hi (sub_nonneg.mpr hi2)]
      have hexp := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hgain hp)
      simpa using mul_le_mul (hbig w hwball) hexp (Real.exp_pos _).le (by positivity : 0 ≤ C * W ^ D)
  have hiU : I ∈ U := by simp [U]
  have hh := Complex.norm_le_of_forall_mem_frontier_norm_le
    (isBounded_ball.subset hsubset) hd hbound (subset_closure hiU)
  rw [he,hφ] at hh
  have hexact : gain * (1 - (I.re^2-I.im^2)/4-I.im) = Real.log W * s := by
    simp [gain]; ring
  rw [hexact,← Real.rpow_def_of_pos (by linarith : 0 < W)] at hh
  rw [Real.rpow_sub (by linarith : 0 < W),← mul_div_assoc, le_div_iff₀ (Real.rpow_pos_of_pos (by linarith : 0 < W) _)]
  exact hh

end HyperbolicPlane

