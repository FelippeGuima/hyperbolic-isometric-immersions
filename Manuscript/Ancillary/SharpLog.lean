import HyperbolicSpace.Definitions
import Manuscript.Planar.LeadingCurl

/- The shared definitions for this module are in HyperbolicSpace.Definitions. -/

/-! §5, the logarithmic exact term in η⁰ and the angular reciprocal
formula on the locus b ≠ 0. -/

noncomputable section
open Real Filter
open scoped ContDiff Topology

namespace HyperbolicPlane.Profiles.Planar

open private angularRatio_smoothAt radialRate limitingCurl_polynomial
  from Manuscript.Planar.LeadingCurl

variable {g : Geometry} {p : Plane}

theorem leadingEta_eq (g : Geometry) (p : Plane) :
    let b := angularRatio g
    let f₁ := -dx b p
    let f₂ := -2 * b p * deriv (radius g) p.1 / radius g p.1 - dt b p
    leadingEta g p = ((f₁ - b p * f₂) / (-b p ^ 2), (-b p * f₁) / (-b p ^ 2)) := by
  simp [leadingEta,curlH,curlDet,dt,partialD,sq]

private theorem leadingLog_deriv (hg : Admissible g.seed g.speed g.c g.E)
    (ht : dt (phase g) p ≠ 0) (hb : angularRatio g p ≠ 0) (v : Plane) :
    fderiv ℝ (leadingLog g) p v = 2 * v.1 * deriv (radius g) p.1 / radius g p.1 +
      fderiv ℝ (angularRatio g) p v / angularRatio g p := by
  let R := fun u : Plane => radius g u.1
  have he : leadingLog g = fun u => log (((fun z => R z ^ 2) * angularRatio g) u) := by
    funext u
    rw [← log_abs (((fun z => R z ^ 2) * angularRatio g) u),Pi.mul_apply,
      abs_mul,abs_of_nonneg (sq_nonneg (R u))]
    rfl
  have hr := (model_radius_smooth hg).differentiable (by simp) p.1
  have hR : HasFDerivAt R (deriv (radius g) p.1 • ContinuousLinearMap.fst ℝ ℝ ℝ) p :=
    hr.hasDerivAt.comp_hasFDerivAt p hasFDerivAt_fst
  have hB := ((angularRatio_smoothAt p ht).differentiableAt (by simp)).hasFDerivAt
  have hn : R p ≠ 0 := (radius_pos hg p.1).ne'
  have hd := (((hR.pow 2).mul hB).log (mul_ne_zero (pow_ne_zero 2 hn) hb)).fderiv
  rw [he,hd]
  change _ = 2 * v.1 * deriv (radius g) p.1 / R p + _
  simp only [Pi.mul_apply,ContinuousLinearMap.smul_apply,ContinuousLinearMap.add_apply,
    smul_eq_mul,nsmul_eq_mul]
  norm_num
  field_simp
  ring

private theorem angular_inv {b : ScalarField} (hh : DifferentiableAt ℝ b p) (hb : b p ≠ 0) :
    dx b⁻¹ p = -dx b p / b p ^ 2 := by
  have line := (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id' p.2)
  have h₁ := ((hh.inv hb).hasFDerivAt.comp_hasDerivAt p.2 line)
  have h₂ := (hh.hasFDerivAt.comp_hasDerivAt p.2 line).inv hb
  exact h₁.unique h₂

/-- The one-form equality η⁰ + d log(R² |b|) = −∂θ(1/b) dt. -/
theorem limiting_logarithmic_form (hg : Admissible g.seed g.speed g.c g.E)
    (ht : dt (phase g) p ≠ 0) (hb : angularRatio g p ≠ 0) :
    leadingEta g p + (dt (leadingLog g) p,dx (leadingLog g) p) =
      (-dx (angularRatio g)⁻¹ p,0) := by
  have hr := (radius_pos hg p.1).ne'
  rw [leadingEta_eq,angular_inv ((angularRatio_smoothAt p ht).differentiableAt (by simp)) hb]
  ext <;> simp [dt,dx,partialD,leadingLog_deriv hg ht hb] <;> field_simp <;> ring

theorem limiting_curl_substitution (hg : Admissible g.seed g.speed g.c g.E)
    (ht : dt (phase g) p ≠ 0) :
    curlPolynomial 0 (fun u => -2 * angularRatio g u * deriv (radius g) u.1 / radius g u.1)
      0 (angularRatio g) p = limitingCurl g p.1 p.2 := by
  rw [← limitingCurl_polynomial hg p ht]
  congr 2
  funext u
  simp [radialRate]
  ring

/-- On each nonzero interval, the polynomial extension agrees with
b⁴ times the second angular derivative of 1/b. -/
theorem limiting_curl_reciprocal (ht : dt (phase g) p ≠ 0) (hb : angularRatio g p ≠ 0) :
    let b := fun θ => angularRatio g (p.1,θ)
    limitingCurl g p.1 p.2 = b p.2 ^ 4 * deriv (deriv (fun θ => (b θ)⁻¹)) p.2 := by
  let b := fun θ => angularRatio g (p.1,θ)
  have hs : ContDiffAt ℝ ∞ b p.2 :=
    (angularRatio_smoothAt p ht).comp p.2 (contDiffAt_const.prodMk contDiffAt_id)
  have hn : b p.2 ≠ 0 := hb
  have hd := (hs.differentiableAt (by simp)).hasDerivAt
  have hd' : DifferentiableAt ℝ (deriv b) p.2 := by
    have h : ContDiffAt ℝ ∞ (fderiv ℝ b) p.2 := hs.fderiv_right (by simp)
    exact (h.clm_apply contDiffAt_const).differentiableAt (by simp)
  have he : deriv (fun θ => (b θ)⁻¹) =ᶠ[𝓝 p.2] (fun θ => -deriv b θ / b θ ^ 2) := by
    have hs' : ContDiffAt ℝ 1 b p.2 := hs.of_le (by simp)
    filter_upwards [hs'.eventually (by simp),hs.continuousAt.eventually_ne hn] with θ h hne
    exact deriv_fun_inv'' (h.differentiableAt le_rfl) hne
  change b p.2 * (2 * deriv b p.2 ^ 2 - b p.2 * deriv (deriv b) p.2) =
    b p.2 ^ 4 * deriv (deriv (fun θ => (b θ)⁻¹)) p.2
  rw [he.deriv_eq,(hd'.hasDerivAt.fun_neg.fun_div (hd.fun_pow 2) (pow_ne_zero 2 hn)).deriv]
  norm_num
  field_simp
  ring

end HyperbolicPlane.Profiles.Planar
