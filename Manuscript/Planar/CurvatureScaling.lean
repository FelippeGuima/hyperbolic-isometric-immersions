import HyperbolicPlane.ReferenceCurvature

/-! The constant rescaling y = cosh(t_cell) x in §5. The determinant and
the curvature numerator transform with the same power of the scale. -/

noncomputable section
open scoped ContDiff
namespace HyperbolicPlane.Profiles.Planar
open Gauss

private def axisFactor (k : ℝ) (i : Fin 2) := if i = 0 then 1 else k

private theorem partial_pullback {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : ℝ} (hk : 0 < k) (i : Fin 2) (f : Plane → E) :
    partialD i (physicalPullback k f) = axisFactor k i • physicalPullback k (partialD i f) := by
  fin_cases i
  · change dt (physicalPullback k f) = (1 : ℝ) • physicalPullback k (dt f)
    rw [one_smul, dt_physicalPullback hk]
  · exact dx_physicalPullback hk f

private theorem partial_scaled_pullback {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : ℝ} (hk : 0 < k) (i : Fin 2) (d : ℝ) (f : Plane → E) :
    partialD i (d • physicalPullback k f) =
      (d * axisFactor k i) • physicalPullback k (partialD i f) := by
  have he : partialD i (d • physicalPullback k f) = d • partialD i (physicalPullback k f) := by
    funext p
    simp [partialD, congrFun (fderiv_const_smul_of_field (𝕜 := ℝ) (f := physicalPullback k f) d) p]
  rw [he, partial_pullback hk, smul_smul]

private theorem induced_pullback {k : ℝ} (hk : 0 < k) (F : Surface) (p : Plane) (i j : Fin 2) :
    induced (physicalPullback k F) i j p =
      axisFactor k i * axisFactor k j * induced F i j (p.1,k*p.2) := by
  simp only [induced, partial_pullback hk, Pi.smul_apply, real_inner_smul_left,
    real_inner_smul_right, physicalPullback, mul_assoc, mul_left_comm]

theorem det_induced_pullback {k : ℝ} (hk : 0 < k) (F : Surface) (p : Plane) :
    det (induced (physicalPullback k F)) p = k^2 * det (induced F) (p.1, k*p.2) := by
  simp [det, induced_pullback hk, axisFactor]
  ring

private theorem lower_pullback {k : ℝ} (hk : 0 < k) {F : Surface} (hf : ContDiff ℝ ∞ F)
    (i j l : Fin 2) :
    lower (induced (physicalPullback k F)) i j l =
      (axisFactor k i * axisFactor k j * axisFactor k l) •
        physicalPullback k (lower (induced F) i j l) := by
  have hp : ContDiff ℝ ∞ (physicalPullback k F) :=
    hf.comp (contDiff_fst.prodMk (contDiff_const.mul contDiff_snd))
  funext p
  rw [lower_induced hp.contDiffAt, partial_pullback hk j, partial_scaled_pullback hk,
    partial_pullback hk l]
  simp only [Pi.smul_apply, physicalPullback, lower_induced hf.contDiffAt, real_inner_smul_left,
    real_inner_smul_right, smul_eq_mul]
  ring

/-- The inverse determinant in the raised terms cancels two powers of k.
The formula holds even at singular metrics under the field convention 0⁻¹=0. -/
theorem curvatureNumerator_pullback {k : ℝ} (hk : 0 < k) {F : Surface} (hf : ContDiff ℝ ∞ F)
    (p : Plane) : curvatureNumerator (induced (physicalPullback k F)) p =
      k^2 * curvatureNumerator (induced F) (p.1, k*p.2) := by
  simp only [curvatureNumerator, lower_pullback hk hf, partial_scaled_pullback hk,
    raisedPair, raise, det_induced_pullback hk, induced_pullback hk, Pi.smul_apply,
    smul_eq_mul, physicalPullback, div_eq_mul_inv, mul_inv_rev]
  simp only [axisFactor, if_true, if_false, one_ne_zero, one_mul, mul_one]
  generalize (det (induced F) (p.1, k * p.2))⁻¹ = D
  field_simp

theorem det_induced_scale (F : Surface) (cell : Cell) (p : Plane) :
    det (induced F) p = Real.cosh (cellMidpoint cell)^2 *
      det (referenceMetric F cell) (p.1,Real.cosh (cellMidpoint cell)*p.2) := by
  have ha := Real.cosh_pos (cellMidpoint cell)
  rw [referenceMetric, det_induced_pullback (inv_pos.mpr ha)]
  simp only [inv_mul_cancel_left₀ ha.ne', Prod.mk.eta, inv_pow, mul_inv_cancel_left₀ (pow_ne_zero _ ha.ne')]

theorem curvatureNumerator_scale {F : Surface} (hf : ContDiff ℝ ∞ F) (cell : Cell) (p : Plane) :
    curvatureNumerator (induced F) p = Real.cosh (cellMidpoint cell)^2 *
      curvatureNumerator (referenceMetric F cell) (p.1,Real.cosh (cellMidpoint cell)*p.2) := by
  have ha := Real.cosh_pos (cellMidpoint cell)
  rw [referenceMetric, curvatureNumerator_pullback (inv_pos.mpr ha) hf]
  simp only [inv_mul_cancel_left₀ ha.ne', Prod.mk.eta, inv_pow, mul_inv_cancel_left₀ (pow_ne_zero _ ha.ne')]

/-- On a single cell the frozen scale is at most four times cosh(t).
Thus error 1/16 for the reference numerator gives the physical bound
needed in the completed Gauss square. -/
theorem physical_curvature_margin {F : Surface} (hf : ContDiff ℝ ∞ F)
    (cell : Cell) (p : Plane) (ht : belongs cell p.1)
    (hm : 1/32 ≤ det (referenceMetric F cell) (p.1, Real.cosh (cellMidpoint cell) * p.2))
    (hk : |curvatureNumerator (referenceMetric F cell) (p.1, Real.cosh (cellMidpoint cell) * p.2) +
      Real.cosh p.1^2 / Real.cosh (cellMidpoint cell)^2| ≤ 1/16) :
    0 < det (induced F) p ∧ -(2*Real.cosh p.1^2) ≤ curvatureNumerator (induced F) p := by
  have ha := Real.cosh_pos (cellMidpoint cell)
  have hs := pow_le_pow_left₀ ha.le (cell_cosh_comparable cell (belongs_cellMidpoint cell) ht) 2
  have h := mul_le_mul_of_nonneg_left (abs_le.mp hk).1 (sq_nonneg (Real.cosh (cellMidpoint cell)))
  rw [mul_add, mul_div_cancel₀ _ (pow_ne_zero 2 ha.ne')] at h
  rw [det_induced_scale F cell p, curvatureNumerator_scale hf cell p]
  exact ⟨mul_pos (sq_pos_of_pos ha) ((by norm_num : (0 : ℝ) < 1/32).trans_le hm),
    by linarith only [hs,h]⟩

end HyperbolicPlane.Profiles.Planar
