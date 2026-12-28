import Manuscript.Planar.Scale
import HyperbolicPlane.FrameDeterminant
import HyperbolicPlane.ScaledMetricError

/-! The physical columns and their pointwise estimates in §5. The
cell midpoint scale is held fixed during differentiation. -/

noncomputable section
namespace HyperbolicPlane.Profiles.Planar
open Real
open private toFastMap from HyperbolicPlane.FastTangents
open private partial_const_smul dt_scaledPullback from HyperbolicPlane.PhysicalScaling

def physicalDatum (F : Surface) (n : ℕ) (c : Cell) (p : Plane) : CramerInput :=
  actualDatum F n c (p.1, frequency n c * p.2)

private abbrev coords := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ)

theorem physical_columns (F : Surface) {n : ℕ} (hn : 1 ≤ n) (c : Cell) (p : Plane) :
    let q := physicalDatum F n c p
    let a := Real.cosh (cellMidpoint c)
    q.1.1.1 = (dt F p).ofLp ∧ q.1.1.2 = a • (dt (dt F) p).ofLp ∧
    q.1.2.1 = a⁻¹ • (dx F p).ofLp ∧ q.1.2.2 = a⁻¹ • (dt (dx F) p).ofLp := by
  let a := cosh (cellMidpoint c)
  let k := frequency n c
  let u : Plane := (p.1,k*p.2)
  let G := fastMap F n c
  have hk : 0 < k := frequency_pos hn c
  have he : G = physicalPullback k⁻¹ F := toFastMap F n c
  have hp (f : Surface) : physicalPullback k⁻¹ f u = f p := by
    simp [physicalPullback, u, hk.ne']
  have hd (f : Surface) : dt (coords ∘ f) u = coords (dt f u) := by
    change fderiv ℝ (coords ∘ f) u (1,0) = coords (fderiv ℝ f u (1,0))
    rw [coords.comp_fderiv]
    rfl
  have hdu : dt (normalizedTangent F n c) u = (k/a) • coords (dt (dx G) u) := by
    change partialD 0 ((k/a) • (coords ∘ dx G)) u = _
    rw [partial_const_smul, Pi.smul_apply]
    exact congrArg ((k/a) • ·) (hd _)
  have hs : (k/a) * k⁻¹ = a⁻¹ := by field_simp
  refine ⟨?_, ?_, ?_, ?_⟩
  · change coords (dt G u) = coords (dt F p)
    rw [he, dt_physicalPullback (inv_pos.mpr hk), hp]
  · change a • dt (coords ∘ dt G) u = a • coords (dt (dt F) p)
    rw [hd, he, dt_physicalPullback (inv_pos.mpr hk), dt_physicalPullback (inv_pos.mpr hk), hp]
  · change (k/a) • coords (dx G u) = a⁻¹ • coords (dx F p)
    rw [he, dx_physicalPullback (inv_pos.mpr hk), Pi.smul_apply, hp, map_smul, smul_smul, hs]
  · change dt (normalizedTangent F n c) u = a⁻¹ • coords (dt (dx F) p)
    rw [hdu, he, dx_physicalPullback (inv_pos.mpr hk), dt_scaledPullback (inv_pos.mpr hk),
      Pi.smul_apply, hp, map_smul, smul_smul, hs]

/-- The factor 2 records the normalization of the mixed column in the
relation matrix. The row exchange has no effect on absolute values. -/
theorem physical_det (F : Surface) {n : ℕ} (hn : 1 ≤ n) (c : Cell) (p : Plane) :
    |(frameMatrix F p).det| =
      2 * Real.cosh (cellMidpoint c) * |(observationFrame (physicalDatum F n c p)).det| := by
  let k := frequency n c
  let u : Plane := (p.1,k*p.2)
  have hk : 0 < k := frequency_pos hn c
  have he : physicalPullback k (fastMap F n c) = F := by
    simpa [frequency, k] using physicalPullback_fastMap F hn c
  have hd := frameDet_physicalPullback hk (fastMap F n c) p
  rw [he] at hd
  rw [hd, abs_mul, abs_of_nonneg (sq_nonneg k), fastFrame_det_scale F hn c u,
    physicalDatum, actual_det, abs_mul, abs_of_pos (cosh_pos _)]
  dsimp [u,k] at *
  field_simp

private theorem scale_residual {a : ℝ} (ha : 0 < a) (X C Y W : Ambient) (x y z : ℝ) :
    WithLp.toLp 2 (a⁻¹ • W.ofLp + (a⁻¹ * x) • X.ofLp + y • (a⁻¹ • Y.ofLp) +
      (a⁻¹ * z / a) • (a • C.ofLp)) =
      a⁻¹ • (W + x • X + y • Y + z • C) := by
  change coords.symm (a⁻¹ • coords W + (a⁻¹ * x) • coords X + y • (a⁻¹ • coords Y) +
      (a⁻¹ * z / a) • (a • coords C)) = _
  simp only [map_add, map_smul, ContinuousLinearEquiv.symm_apply_apply, smul_smul,
    div_mul_cancel₀ _ ha.ne', smul_add, mul_comm y a⁻¹]

/-- Undo the frozen column weights before applying the physical Gauss identity. -/
theorem physical_separation (F : Surface) {n : ℕ} (hn : 1 ≤ n) (c : Cell) (p : Plane)
    (hsep : let q := physicalDatum F n c p;
      ∀ x y z : ℝ, 2 * (Real.cosh p.1 / Real.cosh (cellMidpoint c)) <
        ‖WithLp.toLp 2 (q.1.2.2 + x • q.1.1.1 + y • q.1.2.1 + z • q.1.1.2)‖) :
    ∀ x y z : ℝ, 2 * Real.cosh p.1 <
      ‖dt (dx F) p + x • dt F p + y • dx F p + z • dt (dt F) p‖ := by
  obtain ⟨hX,hC,hY,hW⟩ := physical_columns F hn c p
  let a := Real.cosh (cellMidpoint c)
  have ha : 0 < a := Real.cosh_pos _
  intro x y z
  have h := hsep (a⁻¹ * x) y (a⁻¹ * z / a)
  rw [hX,hC,hY,hW,scale_residual ha, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr ha), ← div_eq_inv_mul, ← mul_div_assoc] at h
  exact (div_lt_div_iff_of_pos_right ha).mp h

/-- Midpoint comparison costs at most a factor four for the scaled tt column. -/
theorem physical_tt_bound (F : Surface) {n : ℕ} (hn : 1 ≤ n) (c : Cell) (p : Plane)
    (ht : belongs c p.1) {B : ℝ}
    (hs : ‖WithLp.toLp 2 (physicalDatum F n c p).1.1.2‖ ≤ B) :
    ‖Real.cosh p.1 • dt (dt F) p‖ ≤ 4 * B := by
  rw [(physical_columns F hn c p).2.1] at hs
  change ‖Real.cosh (cellMidpoint c) • dt (dt F) p‖ ≤ B at hs
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (cosh_pos _)] at hs ⊢
  have h := cell_cosh_comparable c ht (belongs_cellMidpoint c)
  exact (mul_le_mul_of_nonneg_right h (norm_nonneg _)).trans (by rw [mul_assoc]; linarith)

end HyperbolicPlane.Profiles.Planar
