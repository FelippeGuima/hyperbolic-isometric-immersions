import HyperbolicPlane.GaussFrameMargin

/-! Section 5, lines 185–213. All estimates below are in physical coordinates.
The bound on the normal component of the mixed derivative is used for every
shift by a multiple of the tt component, including the Cramer coefficient. -/

noncomputable section
open scoped ContDiff
namespace HyperbolicPlane.Profiles.Planar
open Gauss

/-- Orthogonal projection cannot increase the norm of the scaled tt column. -/
theorem normal_tt_bound {F : Surface} {p : Plane} {a B : ℝ}
    (ha : 0 < a) (hm : det (induced F) p ≠ 0) (hs : ‖a • dt (dt F) p‖ ≤ B) :
    ‖secondForm F p 0 0‖ ≤ B / a := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos ha, mul_comm] at hs
  exact (normalPart_norm_le hm (dt (dt F) p)).trans ((le_div_iff₀ ha).mpr hs)

/-- Each vector M+bA is obtained from the original mixed derivative by
adding a multiple of each of the first three physical frame columns. -/
theorem normal_mixed_shift_bound {F : Surface} {p : Plane} {a : ℝ}
    (hsep : ∀ x y z : ℝ, 2*a < ‖dt (dx F) p + x • dt F p + y • dx F p + z • dt (dt F) p‖)
    (b : ℝ) : 2*a < ‖secondForm F p 0 1 + b • secondForm F p 0 0‖ := by
  let X := dt F p
  let Y := dx F p
  let W := dt (dx F) p
  let C := dt (dt F) p
  let r (v : Ambient) := raise (induced F) p (inner ℝ v X) (inner ℝ v Y)
  have he : secondForm F p 0 1 + b • secondForm F p 0 0 =
      W + (-((r W).1 + b * (r C).1)) • X + (-((r W).2 + b * (r C).2)) • Y + b • C := by
    change W - ((r W).1 • X + (r W).2 • Y) +
      b • (C - ((r C).1 • X + (r C).2 • Y)) = _
    module
  rw [he]
  exact hsep _ _ _

/-- The right hand side of the completed Gauss identity exceeds 2a². -/
theorem gauss_square_scaled {F : Surface} {p : Plane} {a : ℝ} (ha : 0 < a)
    (hf : ContDiff ℝ ∞ F) (hm : det (induced F) p ≠ 0) (hd : (frameMatrix F p).det ≠ 0)
    (hk : -(2*a^2) ≤ curvatureNumerator (induced F) p)
    (hsep : ∀ x y z : ℝ, 2*a < ‖dt (dx F) p + x • dt F p + y • dx F p + z • dt (dt F) p‖) :
    2*a^2 < -detQ F p * ‖secondForm F p 0 0‖^2 := by
  rw [reference_gauss_square hf hm hd]
  have h := normal_mixed_shift_bound hsep (relation F p 3)
  linarith only [hk, pow_lt_pow_left₀ h (by positivity) (by decide : (2 : ℕ) ≠ 0)]

/-- The curvature relation remains invertible, with the physical a⁴ margin,
even when the leading fast acceleration vanishes. -/
theorem negative_det_scaled {F : Surface} {p : Plane} {a B : ℝ}
    (ha : 0 < a) (hB : 0 < B) (hf : ContDiff ℝ ∞ F)
    (hm : det (induced F) p ≠ 0) (hd : (frameMatrix F p).det ≠ 0)
    (hs : ‖a • dt (dt F) p‖ ≤ B)
    (hk : -(2*a^2) ≤ curvatureNumerator (induced F) p)
    (hsep : ∀ x y z : ℝ, 2*a < ‖dt (dx F) p + x • dt F p + y • dx F p + z • dt (dt F) p‖) :
    2*a^4/B^2 < -detQ F p := by
  have hA := normal_tt_bound ha hm hs
  have hmarg := gauss_square_scaled ha hf hm hd hk hsep
  have hpos := pos_of_mul_pos_left (lt_trans (by positivity) hmarg) (sq_nonneg _)
  have h := hmarg.trans_le (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hA 2) hpos.le)
  rw [div_pow, ← mul_div_assoc, lt_div_iff₀ (sq_pos_of_pos ha)] at h
  rw [div_lt_iff₀ (sq_pos_of_pos hB)]
  linarith only [h]

end HyperbolicPlane.Profiles.Planar
