import Manuscript.Planar.MatrixData
import HyperbolicPlane.FiniteCurlTransfer

/-! The two limiting normal coefficients and the polynomial curl on a nonsingular chart, §5. -/

noncomputable section
open Real Filter
open scoped ContDiff Matrix Topology

namespace HyperbolicPlane.Profiles.Planar
open private curl_germ det_continuous from HyperbolicPlane.FiniteCurlTransfer

variable {g : Geometry} {a : ℝ}

private def radialRate (g : Geometry) (p : Plane) := deriv (radius g) p.1 / radius g p.1

private theorem planarModelDatum_smooth (hg : Admissible g.seed g.speed g.c g.E) (a : ℝ) :
    ContDiff ℝ ∞ (modelDatum g a) := by
  have hy := seedY_smooth g.seed hg.2.1 hg.2.2.1
  have hx := modelX_smooth hg
  have hd (i : Fin 2) : ContDiff ℝ ∞ (partialD i (modelX g)) :=
    (hx.fderiv_right (by simp)).clm_apply contDiff_const
  exact (((hy.comp contDiff_fst).prodMk (contDiff_const.smul
      ((contDiff_infty_iff_deriv.mp hy).2.comp contDiff_fst))).prodMk
    ((contDiff_const.smul hx).prodMk (contDiff_const.smul (hd 0)))).prodMk
      (contDiff_const.smul (hd 1))

private theorem phase_dt_contDiff (g : Geometry) : ContDiff ℝ ∞ (dt (phase g)) :=
  ((phase_smooth g).fderiv_right (by simp)).clm_apply contDiff_const

private theorem angularRatio_smoothAt (p : Plane) (ht : dt (phase g) p ≠ 0) :
    ContDiffAt ℝ ∞ (angularRatio g) p := by
  have hx : ContDiff ℝ ∞ (dx (phase g)) :=
    ((phase_smooth g).fderiv_right (by simp)).clm_apply contDiff_const
  exact hx.neg.contDiffAt.div (contDiffAt_const.mul (phase_dt_contDiff g).contDiffAt)
    (mul_ne_zero (by norm_num : (2:ℝ) ≠ 0) ht)

private theorem radialRate_smooth (hg : Admissible g.seed g.speed g.c g.E) :
    ContDiff ℝ ∞ (radialRate g) := by
  have hr := model_radius_smooth hg
  have hd := (contDiff_infty_iff_deriv.mp hr).2
  exact ((hd.div hr (fun t => (radius_pos hg t).ne')).comp contDiff_fst)

/-- Substitution uses the undivided formula even at a zero of b. -/
private theorem limitingCurl_polynomial (hg : Admissible g.seed g.speed g.c g.E)
    (p : Plane) (ht : dt (phase g) p ≠ 0) :
    curlPolynomial 0 (-(0 * 0) - (radialRate g + radialRate g) * angularRatio g)
      0 (angularRatio g) p = limitingCurl g p.1 p.2 := by
  have hl := radialRate_smooth hg
  have he : dx (radialRate g) p = 0 := by
    have h := (hl.differentiable (by simp) p).hasFDerivAt.comp_hasDerivAt p.2
      ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id' p.2))
    exact h.unique (hasDerivAt_const p.2 (radialRate g p))
  have h₀ : ContDiffAt ℝ ∞ (0 : ScalarField) p := contDiffAt_const
  rw [limiting_curl_polynomial (angularRatio g) 0 0 (radialRate g) p
    (angularRatio_smoothAt p ht) h₀ h₀ hl.contDiffAt (by simp [dx, partialD]) he]
  simp [limitingCurl, leadingAngularCurl]

private theorem cramer_identity (g : Geometry) (a : ℝ) (p : Plane)
    (hd : (observationFrame (modelDatum g a p)).det ≠ 0) :
    let v := modelSolution g a p
    v 0 • seedY g.seed g.c p.1 + v 1 • (a • deriv (seedY g.seed g.c) p.1) +
      v 2 • (a⁻¹ • modelX g p) + v 3 • (a⁻¹ • dt (modelX g) p) =
      -(a⁻¹ • dx (modelX g) p) := by
  let M := observationFrame (modelDatum g a p)
  let v := modelSolution g a p
  have hm : M *ᵥ v = -(modelDatum g a p).2 := by
    change M *ᵥ (M⁻¹ *ᵥ _) = _
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hd),
      Matrix.one_mulVec]
  refine Eq.trans ?_ hm
  ext i
  simp [M, v, observationFrame, modelDatum, Matrix.mulVec, dotProduct, Fin.sum_univ_four, mul_comm]

private theorem solve_normal (hg : Admissible g.seed g.speed g.c g.E) (ha : 0 < a)
    (p : Plane) (hd : (observationFrame (modelDatum g a p)).det ≠ 0)
    (w : V 4) (h₀ : w 0 = 0) (h₁ : w 1 = 0) :
    modelSolution g a p 2 * dot w (modelX g p) +
      modelSolution g a p 3 * dot w (dt (modelX g) p) = -dot w (dx (modelX g) p) := by
  have hy : dot w (seedY g.seed g.c p.1) = 0 := by
    have hy := IndependentApproximation.Y_planar g.c p.1
    simp [dot, Fin.sum_univ_four, seedY, h₀, h₁, hy.1, hy.2]
  have hc : dot w (deriv (seedY g.seed g.c) p.1) = 0 := by
    have hc := IndependentApproximation.deriv_Y_planar hg.2.1 hg.2.2.1 p.1
    simp [dot, Fin.sum_univ_four, deriv_seedY g.seed hg.2.1 hg.2.2.1, h₀, h₁, hc.1, hc.2]
  have h := congrArg (fun u => dot w u) (cramer_identity g a p hd)
  have hs (x : V 4) (r : ℝ) : dot w (r • x) = r * dot w x := dotProduct_smul ..
  have hadd (x y : V 4) : dot w (x+y) = dot w x + dot w y := dotProduct_add ..
  have hn (x : V 4) : dot w (-x) = -dot w x := dotProduct_neg ..
  simp only [hs,hadd,hn,hy,hc,mul_zero,zero_add] at h
  apply mul_left_cancel₀ (inv_ne_zero ha.ne')
  linear_combination h

/-- The mixed coefficient is recovered from the quarter turn. Pairing the
same equation with the radial direction recovers the remaining normal coefficient. -/
theorem modelSolution_coefficients (hg : Admissible g.seed g.speed g.c g.E)
    (ha : 0 < a) (p : Plane) (ht : dt (phase g) p ≠ 0)
    (hd : (observationFrame (modelDatum g a p)).det ≠ 0) :
    modelSolution g a p 3 / 2 = angularRatio g p ∧
    modelSolution g a p 2 = -2 * angularRatio g p * (deriv (radius g) p.1 / radius g p.1) := by
  have hperp : dot (modelPerp g p) (modelX g p) = 0 := by
    have h := (referenceRows_perp hg p).2.2.1
    change dot (modelPerp g p) ((cosh p.1)⁻¹ • modelX g p) = 0 at h
    have he (v w : V 4) (r : ℝ) : dot v (r • w) = r * dot v w := dotProduct_smul ..
    rw [he] at h
    exact (mul_eq_zero.mp h).resolve_left (inv_ne_zero (cosh_pos _).ne')
  obtain ⟨hx, ht₀, ht₁, hx₀, hx₁⟩ := modelX_projections hg p
  have ht' := solve_normal hg ha p hd (modelPerp g p) rfl rfl
  rw [hperp, ht₁, hx₁, mul_zero, zero_add] at ht'
  have hr := (radius_pos hg p.1).ne'
  have hb : modelSolution g a p 3 / 2 = angularRatio g p := by
    rw [angularRatio, div_eq_div_iff (by norm_num) (mul_ne_zero (by norm_num) ht)]
    apply mul_left_cancel₀ hr
    linear_combination 2 * ht'
  refine ⟨hb, ?_⟩
  have he := solve_normal hg ha p hd (modelDirection g p) rfl rfl
  rw [hx,ht₀,hx₀] at he
  rw [← hb]
  field_simp [hr]
  linear_combination he

/-- The identification holds on a full neighborhood, so one may take angular
derivatives at the chart point, including at a cell endpoint. -/
theorem modelSolution_curl_germ (hg : Admissible g.seed g.speed g.c g.E)
    (ha : 0 < a) (p : Plane) (ht : (radius g p.1 / cosh p.1) * dt (phase g) p > 3)
    (hd : (observationFrame (modelDatum g a p)).det ≠ 0) :
    ∀ᶠ q in 𝓝 p, curlPolynomial 0 (fun u => modelSolution g a u 2) 0
        (fun u => modelSolution g a u 3 / 2) q = limitingCurl g q.1 q.2 := by
  have hn : dt (phase g) p ≠ 0 := by
    intro hz
    rw [hz,mul_zero] at ht
    norm_num at ht
  have ht' := (phase_dt_contDiff g).continuous.continuousAt.eventually_ne hn
  have hd' := (det_continuous (planarModelDatum_smooth hg a)).continuousAt.eventually_ne hd
  have hb : (fun u => modelSolution g a u 3 / 2) =ᶠ[𝓝 p] angularRatio g := by
    filter_upwards [ht',hd'] with q hq hdet
    exact (modelSolution_coefficients hg ha q hq hdet).1
  have hy : (fun u => modelSolution g a u 2) =ᶠ[𝓝 p]
      -(0 * 0) - (radialRate g + radialRate g) * angularRatio g := by
    filter_upwards [ht',hd'] with q hq hdet
    simp only [(modelSolution_coefficients hg ha q hq hdet).2, Pi.sub_apply, Pi.neg_apply, Pi.mul_apply, Pi.zero_apply,
      Pi.add_apply, radialRate]
    ring
  filter_upwards [curl_germ (ct := 0) (a := 0) .rfl hy .rfl hb, ht'] with q he hq
  exact he.trans (limitingCurl_polynomial hg q hq)

end HyperbolicPlane.Profiles.Planar
