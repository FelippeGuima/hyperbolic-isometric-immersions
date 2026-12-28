import HyperbolicSpace.Definitions
import HyperbolicPlane.Operators

/- The shared definitions for this module are in HyperbolicSpace.Definitions. -/

noncomputable section
open scoped BigOperators

namespace HyperbolicPlane

/-- Equation (2.2) cancels all terms of degree one in the next metric residual. -/
theorem newton_metric_residual (g : Tensor) (f h : Surface) (p : Plane)
    (hf : DifferentiableAt ℝ f p) (hh : DifferentiableAt ℝ h p)
    (hlinear : metricVariation f h p = g p - metricEntries f p) :
    g p - metricEntries (f + h) p = -metricEntries h p := by
  have hadd (i : Fin 2) : partialD i (f + h) p = partialD i f p + partialD i h p := by
    unfold partialD
    rw [fderiv_add hf hh]
    rfl
  have hmetric : metricEntries (f + h) p =
      metricEntries f p + metricVariation f h p + metricEntries h p := by
    funext i
    fin_cases i <;>
      simp [metricEntries, metricVariation, hadd, inner_add_left, inner_add_right, real_inner_comm] <;>
      ring
  rw [hmetric, hlinear]
  abel

def complexVariationEntry (f h : ℂ × ℂ → Fin 4 → ℂ) (p : ℂ × ℂ) (i k : Fin 2) : ℂ :=
  ∑ u, (partialD i f p u * partialD k h p u + partialD k f p u * partialD i h p u)

/-- Pointwise complex residual used for the passage from (6.10) to (6.11). -/
theorem newton_complex_metric_residual (g : ℂ) (f h : ℂ × ℂ → Fin 4 → ℂ)
    (p : ℂ × ℂ) (i k : Fin 2) (hf : DifferentiableAt ℂ f p) (hh : DifferentiableAt ℂ h p)
    (hlinear : complexVariationEntry f h p i k = g - complexMetricEntry f p i k) :
    g - complexMetricEntry (f+h) p i k = -complexMetricEntry h p i k := by
  have hadd (a : Fin 2) : partialD a (f+h) p = partialD a f p + partialD a h p := by
    unfold partialD
    rw [fderiv_add hf hh]
    rfl
  have hmetric : complexMetricEntry (f+h) p i k =
      complexMetricEntry f p i k + complexVariationEntry f h p i k + complexMetricEntry h p i k := by
    unfold complexMetricEntry complexVariationEntry
    simp only [hadd, Pi.add_apply, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro u _
    ring
  rw [hmetric, hlinear]
  ring

/-- The rescaling used after (6.11). -/
def newtonScaled (C B : ℝ) (η : ℕ → ℝ) (j : ℕ) : ℝ := C * B^(j+1) * η j

theorem newton_scaled_step {C B : ℝ} {η : ℕ → ℝ} {j : ℕ}
    (hC : 0 ≤ C) (hB : 0 ≤ B) (hstep : η (j+1) ≤ C * B^j * (η j)^2) :
    newtonScaled C B η (j+1) ≤ (newtonScaled C B η j)^2 := by
  unfold newtonScaled
  calc
    _ ≤ C * B^(j+1+1) * (C * B^j * (η j)^2) :=
      mul_le_mul_of_nonneg_left hstep (by positivity)
    _ = _ := by rw [pow_succ B (j+1), pow_succ B j]; ring

/-- Double-exponential control at each step of a finite, possibly unfinished iteration. -/
theorem newton_majorant {C B : ℝ} {η : ℕ → ℝ} {n : ℕ}
    (hC : 0 ≤ C) (hB : 0 ≤ B) (hη : ∀ j ≤ n, 0 ≤ η j)
    (hstep : ∀ j < n, η (j+1) ≤ C * B^j * (η j)^2) :
    ∀ j ≤ n, newtonScaled C B η j ≤ (newtonScaled C B η 0)^(2^j) := by
  intro j
  induction j with
  | zero => simp
  | succ j ih =>
    intro hj
    have hv : 0 ≤ newtonScaled C B η j := by
      unfold newtonScaled
      exact mul_nonneg (mul_nonneg hC (pow_nonneg hB _)) (hη j (by omega))
    calc
      _ ≤ (newtonScaled C B η j)^2 := newton_scaled_step hC hB (hstep j (by omega))
      _ ≤ ((newtonScaled C B η 0)^(2^j))^2 := pow_le_pow_left₀ hv (ih (by omega)) _
      _ = _ := by rw [pow_succ 2 j, pow_mul]

/-- The exponent loss covers every initial step before double-exponential decay dominates. -/
private theorem newton_exponent_bound (j k : ℕ) :
    j*(k+1)+1 ≤ 2^j + k*(k+1) := by
  induction j with
  | zero => simp
  | succ j ih =>
    by_cases h : j < k
    · exact Nat.add_le_add (Nat.mul_le_mul_right (k+1) (Nat.succ_le_of_lt h))
        (show 1 ≤ 2^(j+1) from Nat.one_le_two_pow) |>.trans_eq (Nat.add_comm _ _)
    · have hpow : j < 2^j := Nat.lt_two_pow_self
      rw [Nat.succ_mul, pow_succ]
      omega

private theorem newton_weight_bound (j k : ℕ) :
    (2 : ℝ)^(j*k) * (1/2 : ℝ)^(2^j-1) ≤
      (2 : ℝ)^(k*(k+1)) * (1/2 : ℝ)^j := by
  simp only [one_div, inv_pow, ← div_eq_mul_inv]
  rw [div_le_div_iff₀ (by positivity) (by positivity), ← pow_add, ← pow_add]
  apply pow_le_pow_right₀ (by norm_num)
  have h := newton_exponent_bound j k
  have hpos : 1 ≤ 2^j := Nat.one_le_two_pow
  rw [Nat.mul_add, Nat.mul_one] at h
  omega

/-- Uniform version of the partial-sum assertion following (6.11), with k=q+j₀.
The constant depends only on k and the estimate includes η₀=0. -/
theorem newton_weighted_partial_sum {C B : ℝ} {η : ℕ → ℝ} (k n : ℕ)
    (hC : 0 < C) (hB : 1 ≤ B) (hη : ∀ j ≤ n, 0 ≤ η j)
    (hstep : ∀ j < n, η (j+1) ≤ C * B^j * (η j)^2)
    (hsmall : newtonScaled C B η 0 ≤ 1/2) :
    ∑ j ∈ Finset.range n, (2 : ℝ)^(j*k) * η j ≤
      (2 * (2 : ℝ)^(k*(k+1))) * η 0 := by
  have hBpos : 0 < B := lt_of_lt_of_le zero_lt_one hB
  have hv0 : 0 ≤ newtonScaled C B η 0 := by
    simpa [newtonScaled] using mul_nonneg (mul_nonneg hC.le hBpos.le) (hη 0 (by omega))
  have hterm (j : ℕ) (hj : j ≤ n) :
      η j ≤ η 0 * (1/2 : ℝ)^(2^j-1) := by
    have he : 2^j = (2^j-1)+1 := by have : 1 ≤ 2^j := Nat.one_le_two_pow; omega
    have hmaj := newton_majorant hC.le hBpos.le hη hstep j hj
    rw [he, pow_succ] at hmaj
    have hs : (newtonScaled C B η 0)^(2^j-1) ≤ (1/2 : ℝ)^(2^j-1) :=
      pow_le_pow_left₀ hv0 hsmall _
    have hpow : B ≤ B^(j+1) := by simpa using (pow_le_pow_right₀ hB (show 1 ≤ j+1 by omega))
    apply (mul_le_mul_iff_right₀ (mul_pos hC hBpos)).mp
    calc
      C * B * η j ≤ newtonScaled C B η j :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hC.le) (hη j hj)
      _ ≤ (newtonScaled C B η 0)^(2^j-1) * newtonScaled C B η 0 := hmaj
      _ ≤ (1/2 : ℝ)^(2^j-1) * newtonScaled C B η 0 := mul_le_mul_of_nonneg_right hs hv0
      _ = _ := by simp [newtonScaled]; ring
  have hgeo : ∑ j ∈ Finset.range n, (1/2 : ℝ)^j ≤ 2 := by
    rw [geom_sum_eq (by norm_num : (1/2 : ℝ) ≠ 1)]
    have hn : 0 ≤ (1/2 : ℝ)^n := by positivity
    norm_num
    linarith
  calc
    _ ≤ ∑ j ∈ Finset.range n, (η 0 * (2 : ℝ)^(k*(k+1))) * (1/2 : ℝ)^j := by
      refine Finset.sum_le_sum fun j hj => ?_
      calc
        _ ≤ (2 : ℝ)^(j*k) * (η 0 * (1/2 : ℝ)^(2^j-1)) :=
          mul_le_mul_of_nonneg_left (hterm j (Finset.mem_range.mp hj).le) (by positivity)
        _ = η 0 * ((2 : ℝ)^(j*k) * (1/2 : ℝ)^(2^j-1)) := by ring
        _ ≤ η 0 * ((2 : ℝ)^(k*(k+1)) * (1/2 : ℝ)^j) :=
          mul_le_mul_of_nonneg_left (newton_weight_bound j k) (hη 0 (by omega))
        _ = _ := by ring
    _ = (η 0 * (2 : ℝ)^(k*(k+1))) * ∑ j ∈ Finset.range n, (1/2 : ℝ)^j := by
      rw [Finset.mul_sum]
    _ ≤ (η 0 * (2 : ℝ)^(k*(k+1))) * 2 :=
      mul_le_mul_of_nonneg_left hgeo (mul_nonneg (hη 0 (by omega)) (by positivity))
    _ = _ := by ring

end HyperbolicPlane
