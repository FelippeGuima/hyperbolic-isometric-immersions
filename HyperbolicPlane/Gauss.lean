import HyperbolicSpace.Definitions
import HyperbolicPlane.DifferentialInverse

/- The shared definitions for this module are in HyperbolicSpace.Definitions. -/

/-! The intrinsic Gauss numerator in coordinates, the Euclidean Gauss equation (2.3),
and the determinant estimate (5.7). -/

noncomputable section
open scoped ContDiff
namespace HyperbolicPlane.Gauss

private theorem partial_inner {F G : Surface} {p : Plane}
    (hf : ContDiffAt ℝ ∞ F p) (hg : ContDiffAt ℝ ∞ G p) (i : Fin 2) :
    partialD i (fun z => inner ℝ (F z) (G z)) p =
      inner ℝ (F p) (partialD i G p) + inner ℝ (partialD i F p) (G p) :=
  fderiv_inner_apply ℝ (hf.differentiableAt (by simp)) (hg.differentiableAt (by simp)) _

open DifferentialInverse (smooth_partial partial_commute)

/-- The first-kind Christoffel symbols are the tangential covector of Fᵢⱼ. -/
theorem lower_induced {F : Surface} {p : Plane} (hF : ContDiffAt ℝ ∞ F p) (i j k : Fin 2) :
    lower (induced F) i j k p = inner ℝ (partialD i (partialD j F) p) (partialD k F p) := by
  have deriv_metric (a b c : Fin 2) : partialD a (induced F b c) p =
      inner ℝ (partialD b F p) (partialD a (partialD c F) p) +
      inner ℝ (partialD a (partialD b F) p) (partialD c F p) :=
    partial_inner (smooth_partial hF b) (smooth_partial hF c) a
  simp only [lower, deriv_metric]
  rw [partial_commute hF j i, partial_commute hF k j, partial_commute hF k i]
  simp only [real_inner_comm]
  ring

private theorem raise_spec {g : Metric} {p : Plane} (hd : det g p ≠ 0) (x y : ℝ) :
    (raise g p x y).1 * g 0 0 p + (raise g p x y).2 * g 0 1 p = x ∧
    (raise g p x y).1 * g 0 1 p + (raise g p x y).2 * g 1 1 p = y := by
  simp only [raise]
  constructor <;> field_simp [hd] <;> unfold det <;> ring

/-- The residual vector is normal to the whole tangent plane at an immersion. -/
theorem normalPart_orthogonal {F : Surface} {p : Plane} (hd : det (induced F) p ≠ 0)
    (U : Ambient) (i : Fin 2) : inner ℝ (normalPart F p U) (partialD i F p) = 0 := by
  have h := raise_spec hd (inner ℝ U (partialD 0 F p)) (inner ℝ U (partialD 1 F p))
  simp only [induced] at h
  have hi : i = 0 ∨ i = 1 := by omega
  rcases hi with rfl | rfl <;> simp only [normalPart, inner_sub_left, inner_add_left, real_inner_smul_left]
  · rw [real_inner_comm (partialD 0 F p) (partialD 1 F p)]
    exact sub_eq_zero.mpr h.1.symm
  · exact sub_eq_zero.mpr h.2.symm

private theorem normal_pair {F : Surface} {p : Plane} (hd : det (induced F) p ≠ 0)
    (U V : Ambient) :
    inner ℝ (normalPart F p U) (normalPart F p V) = inner ℝ U V -
      raisedPair (induced F) p (inner ℝ U (partialD 0 F p)) (inner ℝ U (partialD 1 F p))
        (inner ℝ V (partialD 0 F p)) (inner ℝ V (partialD 1 F p)) := by
  conv_lhs => arg 3; unfold normalPart
  simp only [inner_sub_right, inner_add_right, real_inner_smul_right,
    normalPart_orthogonal hd, mul_zero, add_zero, sub_zero]
  simp only [normalPart, inner_sub_left, inner_add_left, real_inner_smul_left, raisedPair]
  rw [real_inner_comm V (partialD 0 F p), real_inner_comm V (partialD 1 F p)]

/-- The Euclidean Gauss equation for arbitrary smooth coordinates, equation (2.3). -/
theorem gauss_equation (F : Surface) (hF : ContDiff ℝ ∞ F) (p : Plane)
    (hd : det (induced F) p ≠ 0) :
    curvatureNumerator (induced F) p =
      inner ℝ (secondForm F p 0 0) (secondForm F p 1 1) -
        inner ℝ (secondForm F p 0 1) (secondForm F p 0 1) := by
  have hc (i j k : Fin 2) : lower (induced F) i j k =
      fun z => inner ℝ (partialD i (partialD j F) z) (partialD k F z) :=
    funext fun _ => lower_induced hF.contDiffAt i j k
  have hf : ContDiffAt ℝ ∞ F p := hF.contDiffAt
  simp only [curvatureNumerator, hc, secondForm, normal_pair hd,
    partial_inner (smooth_partial (smooth_partial hf _) _) (smooth_partial hf _)]
  rw [partial_commute (smooth_partial hf 1) 0 1, partial_commute hf 1 0,
    real_inner_comm (partialD 1 (partialD 1 F) p) (partialD 0 (partialD 0 F) p)]
  ring

/-- Substitution of the shape relation into (2.3) and completion of the square, (5.7). -/
theorem gauss_determinant_identity (A M : Ambient) (u b ε curvature : ℝ) (hε : ε ≠ 0)
    (hK : curvature = inner ℝ A (-(u/ε) • A - (2*b/ε) • M) - inner ℝ M M) :
    -((ε*u-b^2)/ε^2) * ‖A‖^2 = curvature + ‖M + (b/ε) • A‖^2 := by
  rw [hK, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
  simp only [inner_sub_right, inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right, real_inner_comm M A]
  field_simp
  ring

/-- A single square component normal to A supplies the determinant margin, including at b=0. -/
theorem negative_det_of_margin (A M e : Ambient) (u b ε curvature B : ℝ)
    (hε : 0 < ε) (hB : 0 < B) (hA : ‖A‖ ≤ B) (he : ‖e‖ = 1) (hAe : inner ℝ A e = 0)
    (hK : curvature = inner ℝ A (-(u/ε) • A - (2*b/ε) • M) - inner ℝ M M)
    (hm : 2 + |curvature| < (inner ℝ M e)^2) :
    (2 / B^2) * ε^2 < -(ε*u - b^2) := by
  have hid := gauss_determinant_identity A M u b ε curvature hε.ne' hK
  have hcomp := abs_real_inner_le_norm (M + (b/ε) • A) e
  rw [he, mul_one, inner_add_left, real_inner_smul_left, hAe, mul_zero, add_zero] at hcomp
  have hsq := pow_le_pow_left₀ (abs_nonneg _) hcomp 2
  rw [sq_abs] at hsq
  have hmargin : 2 < curvature + ‖M + (b / ε) • A‖ ^ 2 := by linarith [neg_abs_le curvature]
  rw [← hid] at hmargin
  have hn : 0 < -((ε*u-b^2)/ε^2) := pos_of_mul_pos_left (by linarith : 0 < -((ε*u-b^2)/ε^2)*‖A‖^2) (sq_nonneg _)
  have hup := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hA 2) hn.le
  have hh := hmargin.trans_le hup
  rw [← neg_div, div_mul_eq_mul_div, lt_div_iff₀ (sq_pos_of_pos hε)] at hh
  rw [div_mul_eq_mul_div, div_lt_iff₀ (sq_pos_of_pos hB)]
  linarith

end HyperbolicPlane.Gauss
