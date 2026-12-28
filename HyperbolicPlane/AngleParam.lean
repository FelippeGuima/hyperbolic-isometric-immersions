import HyperbolicSpace.Definitions
import HyperbolicPlane.Angular

/- The shared definitions for this module are in HyperbolicSpace.Definitions. -/

/-! The positive circle reparametrization and its change of frequency in Section 3. -/

noncomputable section
open Set Real Function
open scoped BigOperators Interval ContDiff Topology

namespace HyperbolicPlane.Profiles

theorem template_periodic (A s : ℝ) : Periodic (template A s) (2*π) := by
  intro u
  simp only [template, cos_add_two_pi,
    show 2 * (u + 2*π) = (2*u + 2*π) + 2*π by ring]

theorem template_doubles (A u : ℝ) : template A 1 u = template A 0 (2*u) := by
  simp [template]

theorem density_periodic (A s : ℝ) (ℓ : V 2) : Periodic (density A s ℓ) (2*π) := by
  intro u
  simp only [density, template_periodic A s u]

private theorem mean_double {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hc : Continuous f) (hp : Periodic f (2*π)) :
    mean (fun u => f (2*u)) = mean f := by
  have hper := hp.intervalIntegral_add_zsmul_eq (2 : ℤ) 0 (fun a b => hc.intervalIntegrable a b)
  have h2 : (∫ u in (0:ℝ)..2*(2*π), f u) = (2 : ℝ) • (∫ u in (0:ℝ)..2*π, f u) := by
    simpa [two_zsmul, two_smul, two_mul] using hper
  simp [mean, intervalIntegral.integral_comp_mul_left, h2, smul_smul]

private theorem template_exp_continuous (A s : ℝ) (ℓ : V 2) :
    Continuous (fun u => exp (dot ℓ (template A s u))) := by
  apply Real.continuous_exp.comp
  exact continuous_finset_sum _ fun i _ => continuous_const.mul
    ((continuous_apply i).comp (template_continuous A s))

theorem density_doubles (A : ℝ) (ℓ : V 2) (u : ℝ) :
    density A 1 ℓ u = density A 0 ℓ (2*u) := by
  let f := fun v => exp (dot ℓ (template A 0 v))
  have hp : Periodic f (2*π) := fun v => by simp [f, template_periodic A 0 v]
  simp only [density, template_doubles]
  rw [show mean (fun v => exp (dot ℓ (template A 0 (2*v)))) = mean f from
    mean_double (template_exp_continuous A 0 ℓ) hp]

theorem tilt_endpoints {A : ℝ} (hA : 4 * π < A) {η : V 2} (hη : dot η η ≤ (1/4 : ℝ)^2) :
    tilt A 1 η = tilt A 0 η := by
  apply tilted_mean_injective hA (s := 1) (by constructor <;> norm_num)
  dsimp only
  rw [tilt_spec hA (by constructor <;> norm_num) hη]
  let ℓ := tilt A 0 η
  let f := fun u => density A 0 ℓ u • template A 0 u
  have hc : Continuous f := (density_continuous _ _ _).smul (template_continuous _ _)
  have hp : Periodic f (2*π) := fun u => by
    simp [f, density_periodic A 0 ℓ u, template_periodic A 0 u]
  change η = mean (fun u => density A 1 ℓ u • template A 1 u)
  simp_rw [density_doubles, template_doubles]
  exact (mean_double hc hp).trans (tilt_spec hA (by constructor <;> norm_num) hη) |>.symm

/-- Increasing lift of the circle reparametrization for a fixed tilting vector. -/
def angleLift (A s : ℝ) (ℓ : V 2) (u : ℝ) := ∫ v in (0:ℝ)..u, density A s ℓ v

theorem angleLift_hasDerivAt (A s : ℝ) (ℓ : V 2) (u : ℝ) :
    HasDerivAt (angleLift A s ℓ) (density A s ℓ u) u := by
  have hc := density_continuous A s ℓ
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt

theorem angleLift_strictMono (A s : ℝ) (ℓ : V 2) : StrictMono (angleLift A s ℓ) :=
  strictMono_of_deriv_pos fun u => (angleLift_hasDerivAt A s ℓ u).deriv.symm ▸ density_pos _ _ _ _

theorem angleLift_period (A s : ℝ) (ℓ : V 2) : angleLift A s ℓ (2*π) = 2*π := by
  have hm := mean_density A s ℓ
  change (2*π)⁻¹ * angleLift A s ℓ (2*π) = 1 at hm
  field_simp at hm
  linarith

theorem angleLift_add_period (A s : ℝ) (ℓ : V 2) (u : ℝ) :
    angleLift A s ℓ (u + 2*π) = angleLift A s ℓ u + 2*π := by
  have h := (density_periodic A s ℓ).intervalIntegral_add_eq_add 0 u
    (fun a b => (density_continuous A s ℓ).intervalIntegrable a b)
  simp only [zero_add] at h
  change angleLift A s ℓ (u + 2*π) = angleLift A s ℓ u + angleLift A s ℓ (2*π) at h
  rwa [angleLift_period] at h

theorem angleLift_bijective (A s : ℝ) (ℓ : V 2) : Bijective (angleLift A s ℓ) := by
  have hp := density_periodic A s ℓ
  have hm : 0 < ∫ u in (0:ℝ)..2*π, density A s ℓ u :=
    (by positivity : 0 < 2*π).trans_eq (angleLift_period A s ℓ).symm
  have hc : Continuous (angleLift A s ℓ) :=
    continuous_iff_continuousAt.mpr fun _ => (angleLift_hasDerivAt ..).continuousAt
  exact ⟨(angleLift_strictMono ..).injective, hc.surjective
    (hp.tendsto_atTop_intervalIntegral_of_pos hm (by positivity))
    (hp.tendsto_atBot_intervalIntegral_of_pos hm (by positivity))⟩

private def angleOrderIso (A s : ℝ) (ℓ : V 2) : ℝ ≃o ℝ :=
  (angleLift_strictMono A s ℓ).orderIsoOfSurjective _ (angleLift_bijective A s ℓ).2

private theorem inverse_as_orderIso (A s : ℝ) (ℓ : V 2) :
    invFun (angleLift A s ℓ) = (angleOrderIso A s ℓ).symm := by
  funext y
  apply (angleLift_bijective A s ℓ).1
  exact (rightInverse_invFun (angleLift_bijective ..).2 y).trans
    ((angleOrderIso A s ℓ).apply_symm_apply y).symm

theorem angleInverse_hasDerivAt (A s : ℝ) (ℓ : V 2) (u : ℝ) :
    HasDerivAt (invFun (angleLift A s ℓ))
      (density A s ℓ (invFun (angleLift A s ℓ) u))⁻¹ u := by
  apply HasDerivAt.of_local_left_inverse
  · rw [inverse_as_orderIso]
    exact (angleOrderIso A s ℓ).symm.continuous.continuousAt
  · exact angleLift_hasDerivAt ..
  · exact (density_pos ..).ne'
  · exact Filter.Eventually.of_forall (rightInverse_invFun (angleLift_bijective ..).2)

theorem angleLift_doubles (A : ℝ) (ℓ : V 2) (u : ℝ) :
    angleLift A 1 ℓ u = angleLift A 0 ℓ (2*u)/2 := by
  simp [angleLift, density_doubles, intervalIntegral.integral_comp_mul_left, div_eq_inv_mul]

theorem reparametrized_doubles {A : ℝ} (hA : 4 * π < A) {η : V 2}
    (hη : dot η η ≤ (1/4 : ℝ)^2) (θ : ℝ) :
    reparametrized A 1 η θ = reparametrized A 0 η (2*θ) := by
  let ℓ := tilt A 0 η
  change template A 1 (invFun (angleLift A 1 (tilt A 1 η)) θ) =
    template A 0 (invFun (angleLift A 0 ℓ) (2*θ))
  rw [tilt_endpoints hA hη, template_doubles]
  congr 1
  apply (angleLift_bijective A 0 ℓ).1
  rw [rightInverse_invFun (angleLift_bijective ..).2]
  have he := angleLift_doubles A ℓ (invFun (angleLift A 1 ℓ) θ)
  rw [rightInverse_invFun (angleLift_bijective ..).2] at he
  linarith

theorem reparametrized_periodic (A s : ℝ) (η : V 2) : Periodic (reparametrized A s η) (2*π) := by
  let ℓ := tilt A s η
  let τ := angleLift A s ℓ
  have hi : LeftInverse (invFun τ) τ := leftInverse_invFun (angleLift_bijective A s ℓ).1
  have hr : RightInverse (invFun τ) τ := rightInverse_invFun (angleLift_bijective A s ℓ).2
  intro u
  have hinv : invFun τ (u + 2*π) = invFun τ u + 2*π := by
    apply (angleLift_bijective A s ℓ).1
    change τ (invFun τ (u + 2*π)) = angleLift A s ℓ (invFun τ u + 2*π)
    rw [hr, angleLift_add_period]
    exact congrArg (· + 2*π) (hr u).symm
  change template A s (invFun τ (u + 2*π)) = template A s (invFun τ u)
  rw [hinv, template_periodic]

theorem mean_reparametrized_all_switches {A s : ℝ} (hA : 4 * π < A)
    {η : V 2} (hη : dot η η ≤ (1/4 : ℝ)^2) : mean (reparametrized A s η) = η := by
  let ℓ := tilt A s η
  let τ := angleLift A s ℓ
  have hi : LeftInverse (invFun τ) τ := leftInverse_invFun (angleLift_bijective A s ℓ).1
  have hc : Continuous (reparametrized A s η) := by
    change Continuous (template A s ∘ invFun (angleLift A s ℓ))
    rw [inverse_as_orderIso]
    exact (template_continuous _ _).comp (angleOrderIso A s ℓ).symm.continuous
  have h := intervalIntegral.integral_comp_smul_deriv (a := 0) (b := 2*π)
    (fun x _ => angleLift_hasDerivAt A s ℓ x) (density_continuous A s ℓ).continuousOn hc
  have hcomp (u : ℝ) : (reparametrized A s η ∘ angleLift A s ℓ) u = template A s u := by
    change template A s (invFun τ (τ u)) = _
    rw [hi]
  have hz : angleLift A s ℓ 0 = 0 := by simp [angleLift]
  simp only [hcomp, angleLift_period, hz] at h
  exact (congrArg (fun a : V 2 => (2*π)⁻¹ • a) h.symm).trans (tilt_spec_all_switches hA hη)

theorem mean_reparametrized {A s : ℝ} (hA : 4 * π < A) (_hs : s ∈ Icc 0 1)
    {η : V 2} (hη : dot η η ≤ (1/4 : ℝ)^2) : mean (reparametrized A s η) = η :=
  mean_reparametrized_all_switches (s := s) hA hη

theorem template_smooth (A s : ℝ) : ContDiff ℝ ∞ (template A s) := by
  apply contDiff_pi.mpr
  intro i
  fin_cases i <;> simp [template] <;> fun_prop

theorem angleLift_smooth (A s : ℝ) (ℓ : V 2) : ContDiff ℝ ∞ (angleLift A s ℓ) := by
  apply contDiff_infty_iff_deriv.mpr
  refine ⟨fun x => (angleLift_hasDerivAt A s ℓ x).differentiableAt, ?_⟩
  rw [show deriv (angleLift A s ℓ) = density A s ℓ from funext fun x => (angleLift_hasDerivAt ..).deriv]
  unfold density dot
  simp [Fin.sum_univ_two, template]
  fun_prop

theorem angleInverse_smooth (A s : ℝ) (ℓ : V 2) : ContDiff ℝ ∞ (invFun (angleLift A s ℓ)) := by
  rw [inverse_as_orderIso, contDiff_iff_contDiffAt]
  let h := (angleOrderIso A s ℓ).toHomeomorph.toOpenPartialHomeomorph
  intro y
  apply h.contDiffAt_symm (by simp [h])
  · exact (angleLift_hasDerivAt A s ℓ _).hasFDerivAt_equiv (density_pos ..).ne'
  · exact (angleLift_smooth A s ℓ).contDiffAt

theorem reparametrized_smooth_angle (A s : ℝ) (η : V 2) : ContDiff ℝ ∞ (reparametrized A s η) :=
  (template_smooth A s).comp (angleInverse_smooth A s (tilt A s η))

open MeasureTheory Filter Metric

section ParameterIntegration

variable {P E : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Smoothness of the centered angular primitive when the integrand depends smoothly on parameters. -/
theorem primitive_param_smooth {f : P × ℝ → E} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (fun p : P × ℝ => primitive (fun u => f (p.1,u)) p.2) := by
  let F := fun (p : P × ℝ) => ∫ u in (0:ℝ)..p.2, f (p.1,u)
  let G := fun (x : (P × ℝ) × ℝ) => f (x.1.1,x.1.2*x.2)
  have hG : ContDiff ℝ ∞ G := hf.comp (by fun_prop : ContDiff ℝ ∞ (fun x : (P × ℝ) × ℝ => (x.1.1,x.1.2*x.2)))
  have hI : ContDiff ℝ ∞ (fun p : P × ℝ => ∫ u in (0:ℝ)..1, G (p,u)) :=
    contDiff_infty.mpr fun n => integral_param_contDiff_nat n hG 0 1
  have hF : ContDiff ℝ ∞ F := by
    have he (p : P × ℝ) : F p = p.2 • ∫ u in (0:ℝ)..1, G (p,u) := by
      change _ = p.2 • ∫ u in (0:ℝ)..1, f (p.1,p.2*u)
      simpa [F] using (intervalIntegral.smul_integral_comp_mul_left (fun u => f (p.1,u)) (a := 0) (b := 1) p.2).symm
    rw [funext he]
    exact contDiff_snd.smul hI
  exact hF.sub ((mean_param_smooth hF).comp contDiff_fst)

end ParameterIntegration

private abbrev TiltParameters := (ℝ × V 2) × V 2

private def displacement (A : ℝ) (p : TiltParameters) (u : ℝ) : V 2 :=
  template A p.1.1 u - p.1.2

private def momentIntegrand (A : ℝ) (x : TiltParameters × ℝ) : V 2 :=
  let d := displacement A x.1 x.2
  exp (dot x.1.2 d) • d

private def momentResidual (A : ℝ) (p : TiltParameters) : V 2 :=
  mean (fun u => momentIntegrand A (p,u))

private def momentMap (A : ℝ) (p : TiltParameters) : TiltParameters := (p.1, momentResidual A p)

private theorem displacement_smooth (A : ℝ) :
    ContDiff ℝ ∞ (fun x : TiltParameters × ℝ => displacement A x.1 x.2) := by
  apply contDiff_pi.mpr
  intro i
  fin_cases i <;> simp [displacement, template] <;> fun_prop

private theorem momentIntegrand_smooth (A : ℝ) : ContDiff ℝ ∞ (momentIntegrand A) := by
  unfold momentIntegrand dot
  apply ContDiff.smul _ (displacement_smooth A)
  simp only [Fin.sum_univ_two]
  have h0 := (contDiff_apply (𝕜 := ℝ) (E := ℝ) (ι := Fin 2) 0).comp (displacement_smooth A)
  have h1 := (contDiff_apply (𝕜 := ℝ) (E := ℝ) (ι := Fin 2) 1).comp (displacement_smooth A)
  apply Real.contDiff_exp.comp
  exact ((by fun_prop : ContDiff ℝ ∞ (fun x : TiltParameters × ℝ => x.1.2 0)).mul h0).add
    ((by fun_prop : ContDiff ℝ ∞ (fun x : TiltParameters × ℝ => x.1.2 1)).mul h1)

private theorem momentResidual_eq (A : ℝ) (p : TiltParameters) :
    momentResidual A p = (mean (fun u => exp (dot p.2 (template A p.1.1 u))) /
      exp (dot p.2 p.1.2)) •
      (mean (fun u => density A p.1.1 p.2 u • template A p.1.1 u) - p.1.2) := by
  let Z := mean (fun u => exp (dot p.2 (template A p.1.1 u)))
  let K := Z / exp (dot p.2 p.1.2)
  let ρ := density A p.1.1 p.2
  let w := template A p.1.1
  have hd (u : ℝ) : dot p.2 (displacement A p u) = dot p.2 (w u) - dot p.2 p.1.2 := by
    simp [displacement, w, dot, Fin.sum_univ_two]; ring
  have he (u : ℝ) : momentIntegrand A (p,u) = K • (ρ u • w u - ρ u • p.1.2) := by
    rw [momentIntegrand, hd, exp_sub, ← smul_sub, smul_smul]
    change (_ / _) • (w u - p.1.2) = (Z / _ * (exp _ / Z)) • (w u - p.1.2)
    congr 1
    field_simp [show Z ≠ 0 from (partition_pos ..).ne']
    rfl
  have hm : mean (fun u => ρ u • p.1.2) = p.1.2 := by
    simp only [mean, intervalIntegral.integral_smul_const, smul_smul]
    change mean ρ • p.1.2 = p.1.2
    rw [mean_density, one_smul]
  have hs : mean (fun u => ρ u • w u - ρ u • p.1.2) =
      mean (fun u => ρ u • w u) - mean (fun u => ρ u • p.1.2) := by
    have hc := density_continuous A p.1.1 p.2
    rw [mean, intervalIntegral.integral_sub ((hc.smul (template_continuous ..)).intervalIntegrable _ _)
      ((hc.smul continuous_const).intervalIntegrable _ _), smul_sub]
    rfl
  change mean (fun u => momentIntegrand A (p,u)) = K • (mean (fun u => ρ u • w u) - p.1.2)
  simp_rw [he]
  calc
    _ = K • mean (fun u => ρ u • w u - ρ u • p.1.2) := by
      simp only [mean, intervalIntegral.integral_smul]
      exact smul_comm _ _ _
    _ = _ := by rw [hs, hm]

private theorem momentResidual_zero_iff (A : ℝ) (p : TiltParameters) :
    momentResidual A p = 0 ↔ (mean (fun u => density A p.1.1 p.2 u • template A p.1.1 u)) = p.1.2 := by
  rw [momentResidual_eq, smul_eq_zero, sub_eq_zero]
  simp [(div_pos (partition_pos A p.1.1 p.2) (exp_pos _)).ne']

private theorem momentMap_smooth (A : ℝ) : ContDiff ℝ ∞ (momentMap A) :=
  contDiff_fst.prodMk (mean_param_smooth (momentIntegrand_smooth A))

private theorem momentParam_vertical (A : ℝ) (p : TiltParameters) (v : V 2) (u : ℝ) :
    partialParam (momentIntegrand A) (p,u) (0,v) =
      (exp (dot p.2 (displacement A p u)) * dot v (displacement A p u)) • displacement A p u := by
  let B := displacement A p u
  let a := dot p.2 B
  let b := dot v B
  have he (r : ℝ) : momentIntegrand A (p + r • (0,v),u) = exp (a + r*b) • B := by
    change exp (dot (p.2 + r • v) (displacement A (p + r • (0,v)) u)) • _ = _
    have hd : displacement A (p + r • (0,v)) u = B := by simp [B, displacement]
    rw [hd]
    congr 2
    simp [a, b, dot, Fin.sum_univ_two]; ring
  have h0 : HasFDerivAt (momentIntegrand A) (fderiv ℝ (momentIntegrand A) (p,u)) (p,u) :=
    ((momentIntegrand_smooth A).differentiable (by simp) (p,u)).hasFDerivAt
  have h : HasFDerivAt (fun q => momentIntegrand A (q,u)) (partialParam (momentIntegrand A) (p,u)) p :=
    HasFDerivAt.comp (g := momentIntegrand A) (f := fun q : TiltParameters => (q,u)) p h0
      (hasFDerivAt_prodMk_left (𝕜 := ℝ) p u)
  have hl := h.hasLineDerivAt (0,v)
  change HasDerivAt (fun r : ℝ => momentIntegrand A (p + r • (0,v),u)) _ 0 at hl
  simp_rw [he] at hl
  exact hl.unique (by simpa using (((hasDerivAt_const (0:ℝ) a).add
    ((hasDerivAt_id' (0:ℝ)).mul_const b)).exp.smul_const B))

private theorem momentResidual_vertical_pos {A : ℝ} (hA : 4*π < A) (p : TiltParameters)
    {v : V 2} (hv : v ≠ 0) :
    0 < dot v (fderiv ℝ (momentResidual A) p (0,v)) := by
  let B := fun u => displacement A p u
  let g := fun u => exp (dot p.2 (B u))
  let b := fun u => dot v (B u)
  let L : V 2 →L[ℝ] ℝ := v 0 • ContinuousLinearMap.proj 0 + v 1 • ContinuousLinearMap.proj 1
  have hL (x : V 2) : L x = dot v x := by simp [L, dot, Fin.sum_univ_two]
  have hB : Continuous B := (template_continuous A _).sub continuous_const
  have hdot (c : V 2) : Continuous (fun u => dot c (B u)) := continuous_finset_sum _ fun i _ =>
    continuous_const.mul ((continuous_apply i).comp hB)
  have hg : Continuous g := Real.continuous_exp.comp (hdot _)
  have hb : Continuous b := hdot _
  have hD := (integral_param_hasFDeriv (momentIntegrand_smooth A) p 0 (2*π)).const_smul ((2*π)⁻¹)
  have hcf : Continuous (fun u => partialParam (momentIntegrand A) (p,u)) :=
    (partialParam_smooth (momentIntegrand_smooth A)).continuous.comp (continuous_const.prodMk continuous_id)
  have hr : fderiv ℝ (momentResidual A) p (0,v) = mean (fun u => (g u * b u) • B u) := by
    have h := congrArg (fun d : TiltParameters →L[ℝ] V 2 => d (0,v)) hD.fderiv
    simpa only [momentResidual, mean, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.intervalIntegral_apply (hcf.intervalIntegrable _ _), momentParam_vertical] using h
  rw [hr, ← hL]
  have hc := (hg.mul hb).smul hB
  have he : L (mean (fun u => (g u * b u) • B u)) = mean (fun u => g u * b u ^ 2) := by
    simp only [mean, map_smul, ← L.intervalIntegral_comp_comm (hc.intervalIntegrable _ _)]
    congr 2
    funext u
    rw [hL, smul_eq_mul]
    change g u * b u * b u = _
    ring
  rw [he]
  apply mul_pos (by positivity : 0 < (2*π)⁻¹)
  apply intervalIntegral.integral_pos (by positivity) (hg.mul (hb.pow 2)).continuousOn
    (fun u _ => mul_nonneg (exp_pos _).le (sq_nonneg _))
  obtain ⟨u,hu,hn⟩ := exists_dot_template_ne_all_switches (s := p.1.1) hA hv (dot v p.1.2)
  have hne : b u ≠ 0 := by
    have he' : b u = dot v (template A p.1.1 u) - dot v p.1.2 := by
      simp [b, B, displacement, dot, Fin.sum_univ_two]; ring
    exact he'.trans_ne (sub_ne_zero.mpr hn)
  exact ⟨u,hu,mul_pos (exp_pos _) (sq_pos_of_ne_zero hne)⟩

private theorem momentMap_deriv_bijective {A : ℝ} (hA : 4*π < A) (p : TiltParameters)
    : Bijective (fderiv ℝ (momentMap A) p) := by
  let D := fderiv ℝ (momentMap A) p
  have hmap (y : TiltParameters) : D y = (y.1, fderiv ℝ (momentResidual A) p y) := by
    have hres := (mean_param_smooth (momentIntegrand_smooth A)).differentiable (by simp) p
    have h := (hasFDerivAt_fst (𝕜 := ℝ) (p := p)).prodMk hres.hasFDerivAt
    exact congrArg (fun d : TiltParameters →L[ℝ] TiltParameters => d y) h.fderiv
  have hker : LinearMap.ker D.toLinearMap = ⊥ := by
    apply LinearMap.ker_eq_bot'.mpr
    rintro ⟨q,v⟩ hy
    change D (q,v) = 0 at hy
    rw [hmap] at hy
    have hq : q = 0 := congrArg Prod.fst hy
    subst q
    have hz : fderiv ℝ (momentResidual A) p (0,v) = 0 := congrArg Prod.snd hy
    suffices v = 0 by simp [this]
    by_contra hv
    have hh := momentResidual_vertical_pos hA p hv
    simp [hz,dot] at hh
  have hi := LinearMap.ker_eq_bot.mp hker
  exact ⟨hi, LinearMap.injective_iff_surjective.mp hi⟩

/-- The IFT supplies a genuine ambient germ even for an admissible bias on the circle
of radius 1/4. Nearby solvability follows from the local inverse itself. -/
theorem tilt_smoothAt_all_switches {A : ℝ} (hA : 4*π < A) (q : ℝ × V 2)
    (hq : dot q.2 q.2 ≤ (1/4 : ℝ)^2) :
    ContDiffAt ℝ ∞ (fun u : ℝ × V 2 => tilt A u.1 u.2) q := by
  let p : TiltParameters := (q, tilt A q.1 q.2)
  let Φ := momentMap A
  let D := fderiv ℝ Φ p
  have hbij := momentMap_deriv_bijective hA p
  let e := ContinuousLinearEquiv.ofBijective D (LinearMap.ker_eq_bot.mpr hbij.1)
    (LinearMap.range_eq_top.mpr hbij.2)
  have hc : ContDiffAt ℝ ∞ Φ p := (momentMap_smooth A).contDiffAt
  have hder : HasFDerivAt Φ (e : TiltParameters →L[ℝ] TiltParameters) p := by
    rw [show (e : TiltParameters →L[ℝ] TiltParameters) = D from ContinuousLinearEquiv.coe_ofBijective ..]
    exact ((momentMap_smooth A).differentiable (by simp) p).hasFDerivAt
  have hzero := (momentResidual_zero_iff A p).2 (tilt_spec_all_switches hA hq)
  have hp : Φ p = (q,0) := Prod.ext rfl hzero
  let I := hc.localInverse hder (by simp)
  have hI : ContDiffAt ℝ ∞ I (q,0) := hp ▸ hc.to_localInverse hder (by simp)
  have hright : ∀ᶠ z in 𝓝 (q,0), Φ (I z) = z := by
    rw [← hp]
    exact (hc.hasStrictFDerivAt' hder (by simp)).eventually_right_inverse
  have hnear : ∀ᶠ q' in 𝓝 q, Φ (I (q',0)) = (q',0) :=
    (continuous_id.prodMk (continuous_const (y := (0 : V 2)))).continuousAt.tendsto.eventually hright
  have hi : ContDiffAt ℝ ∞ (fun q' => (I (q',0)).2) q :=
    (hI.comp q (contDiffAt_id.prodMk contDiffAt_const)).snd
  apply hi.congr_of_eventuallyEq
  filter_upwards [hnear] with q' hq'
  have hfst : (I (q',0)).1 = q' := congrArg Prod.fst hq'
  have hz : momentResidual A (I (q',0)) = 0 := congrArg Prod.snd hq'
  have hmean := (momentResidual_zero_iff A (I (q',0))).mp hz
  rw [hfst] at hmean
  have hsel : mean (fun u => density A q'.1 (tilt A q'.1 q'.2) u • template A q'.1 u) = q'.2 :=
    Classical.epsilon_spec (show ∃ ℓ : V 2, mean (fun u => density A q'.1 ℓ u • template A q'.1 u) = q'.2 from ⟨_,hmean⟩)
  exact tilted_mean_injective_all_switches hA (hsel.trans hmean.symm)

/-- Smooth dependence of the unique tilting vector throughout the closed parameter set. -/
theorem tilt_smoothOn_all_switches {A : ℝ} (hA : 4*π < A) :
    ContDiffOn ℝ ∞ (fun q : ℝ × V 2 => tilt A q.1 q.2)
      {q | dot q.2 q.2 ≤ (1/4 : ℝ)^2} :=
  fun q hq => (tilt_smoothAt_all_switches hA q hq).contDiffWithinAt

theorem tilt_smoothOn {A : ℝ} (hA : 4*π < A) :
    ContDiffOn ℝ ∞ (fun q : ℝ × V 2 => tilt A q.1 q.2)
      {q | q.1 ∈ Icc 0 1 ∧ dot q.2 q.2 ≤ (1/4 : ℝ)^2} :=
  (tilt_smoothOn_all_switches hA).mono (fun _ h => h.2)

private abbrev AngularParameters := (ℝ × V 2) × ℝ

private theorem density_param_smooth (A : ℝ) :
    ContDiff ℝ ∞ (fun p : AngularParameters => density A p.1.1 p.1.2 p.2) := by
  let f := fun p : AngularParameters => exp (dot p.1.2 (template A p.1.1 p.2))
  have hf : ContDiff ℝ ∞ f := by
    simp [f, template, dot, Fin.sum_univ_two]; fun_prop
  have hZ := mean_param_smooth hf
  exact hf.div (hZ.comp contDiff_fst) (fun x => (partition_pos A x.1.1 x.1.2).ne')

private theorem angleLift_param_smooth (A : ℝ) :
    ContDiff ℝ ∞ (fun p : AngularParameters => angleLift A p.1.1 p.1.2 p.2) := by
  let f := fun x : AngularParameters × ℝ => density A x.1.1.1 x.1.1.2 (x.1.2*x.2)
  have hlin : ContDiff ℝ ∞ (fun x : AngularParameters × ℝ => (x.1.1, x.1.2*x.2)) := by fun_prop
  have hf : ContDiff ℝ ∞ f := ContDiff.comp (g := fun p : AngularParameters => density A p.1.1 p.1.2 p.2)
    (f := fun x : AngularParameters × ℝ => (x.1.1,x.1.2*x.2)) (density_param_smooth A) hlin
  have hi : ContDiff ℝ ∞ (fun p : AngularParameters => ∫ u in (0:ℝ)..1, f (p,u)) :=
    contDiff_infty.mpr fun n => integral_param_contDiff_nat n hf 0 1
  have he (p : AngularParameters) : angleLift A p.1.1 p.1.2 p.2 =
      p.2 * ∫ u in (0:ℝ)..1, f (p,u) := by
    change angleLift A p.1.1 p.1.2 p.2 = p.2 • ∫ u in (0:ℝ)..1, density A p.1.1 p.1.2 (p.2*u)
    rw [intervalIntegral.smul_integral_comp_mul_left, mul_zero, mul_one]
    rfl
  rw [funext he]
  exact contDiff_snd.mul hi

private def angleMap (A : ℝ) (p : AngularParameters) : AngularParameters :=
  (p.1, angleLift A p.1.1 p.1.2 p.2)

private theorem angleMap_smooth (A : ℝ) : ContDiff ℝ ∞ (angleMap A) :=
  contDiff_fst.prodMk (angleLift_param_smooth A)

private theorem angleMap_injective (A : ℝ) : Injective (angleMap A) := by
  rintro ⟨q,u⟩ ⟨p,v⟩ h
  have he : q = p := congrArg Prod.fst h
  subst p
  exact Prod.ext rfl ((angleLift_bijective A q.1 q.2).1 (congrArg Prod.snd h))

private theorem angleMap_deriv_bijective (A : ℝ) (p : AngularParameters) :
    Bijective (fderiv ℝ (angleMap A) p) := by
  let D := fderiv ℝ (angleMap A) p
  let T := fun z : AngularParameters => angleLift A z.1.1 z.1.2 z.2
  have hT := ((angleLift_param_smooth A).differentiable (by simp) p).hasFDerivAt
  have hmap (z : AngularParameters) : D z = (z.1, fderiv ℝ T p z) :=
    congrArg (fun d : AngularParameters →L[ℝ] AngularParameters => d z)
      ((hasFDerivAt_fst (𝕜 := ℝ) (p := p)).prodMk hT).fderiv
  have hvert : (fderiv ℝ T p).comp (ContinuousLinearMap.inr ℝ (ℝ × V 2) ℝ) =
      (1 : ℝ →L[ℝ] ℝ).smulRight (density A p.1.1 p.1.2 p.2) := by
    have hc := HasFDerivAt.comp (f := fun u : ℝ => (p.1,u)) (g := T) p.2 hT
      (hasFDerivAt_prodMk_right (𝕜 := ℝ) p.1 p.2)
    exact hc.unique (angleLift_hasDerivAt A p.1.1 p.1.2 p.2).hasFDerivAt
  have hker : LinearMap.ker D.toLinearMap = ⊥ := by
    apply LinearMap.ker_eq_bot'.mpr
    rintro ⟨q,u⟩ hz
    change D (q,u) = 0 at hz
    rw [hmap] at hz
    have hq : q = 0 := congrArg Prod.fst hz
    subst q
    have he : fderiv ℝ T p (0,u) = 0 := congrArg Prod.snd hz
    have hu := congrArg (fun d : ℝ →L[ℝ] ℝ => d u) hvert
    change fderiv ℝ T p (0,u) = u * density A p.1.1 p.1.2 p.2 at hu
    rw [he] at hu
    simp [(mul_eq_zero.mp hu.symm).resolve_right (density_pos ..).ne']
  have hi := LinearMap.ker_eq_bot.mp hker
  exact ⟨hi, LinearMap.injective_iff_surjective.mp hi⟩

theorem angleInverse_param_smooth (A : ℝ) :
    ContDiff ℝ ∞ (fun p : (ℝ × V 2) × ℝ => invFun (angleLift A p.1.1 p.1.2) p.2) := by
  let g := fun q : AngularParameters => (q.1, invFun (angleLift A q.1.1 q.1.2) q.2)
  have hright (q : AngularParameters) : angleMap A (g q) = q :=
    Prod.ext rfl (rightInverse_invFun (angleLift_bijective ..).2 q.2)
  apply contDiff_iff_contDiffAt.mpr
  intro q
  let p := g q
  let D := fderiv ℝ (angleMap A) p
  have hbij := angleMap_deriv_bijective A p
  let e := ContinuousLinearEquiv.ofBijective D (LinearMap.ker_eq_bot.mpr hbij.1)
    (LinearMap.range_eq_top.mpr hbij.2)
  have hc := (angleMap_smooth A).contDiffAt (x := p)
  have hder : HasFDerivAt (angleMap A) (e : AngularParameters →L[ℝ] AngularParameters) p := by
    rw [show (e : AngularParameters →L[ℝ] AngularParameters) = D from ContinuousLinearEquiv.coe_ofBijective ..]
    exact ((angleMap_smooth A).differentiable (by simp) p).hasFDerivAt
  have hloc := hc.to_localInverse hder (by simp)
  rw [show angleMap A p = q from hright q] at hloc
  apply hloc.snd.congr_of_eventuallyEq
  have he := (hc.hasStrictFDerivAt' hder (by simp)).eventually_right_inverse
  rw [show angleMap A p = q from hright q] at he
  filter_upwards [he] with y hy
  exact congrArg Prod.snd (angleMap_injective A ((hright y).trans hy.symm))

set_option maxHeartbeats 650000 in
/-- Joint ambient smoothness at each allowed switch, bias and angle. -/
theorem reparametrized_param_smoothAt {A : ℝ} (hA : 4*π < A) (q : (ℝ × V 2) × ℝ)
    (hq : dot q.1.2 q.1.2 ≤ (1/4 : ℝ)^2) :
    ContDiffAt ℝ ∞ (fun p : (ℝ × V 2) × ℝ => reparametrized A p.1.1 p.1.2 p.2) q := by
  have htilt : ContDiffAt ℝ ∞ (fun x : AngularParameters => tilt A x.1.1 x.1.2) q :=
    (tilt_smoothAt_all_switches hA q.1 hq).comp q contDiffAt_fst
  have hfst : ContDiffAt ℝ ∞ (fun x : AngularParameters => x.1.1) q := by fun_prop
  let args := fun p : AngularParameters => ((p.1.1,tilt A p.1.1 p.1.2),p.2)
  have hargs : ContDiffAt ℝ ∞ args q := (hfst.prodMk htilt).prodMk contDiffAt_snd
  have hinv := (angleInverse_param_smooth A).contDiffAt.comp q hargs
  have ht : ContDiff ℝ ∞ (fun u : ℝ × ℝ => template A u.1 u.2) := by
    apply contDiff_pi.mpr
    intro i
    fin_cases i <;> simp [template] <;> fun_prop
  let angularArg := fun p : AngularParameters => (p.1.1, invFun (angleLift A (args p).1.1 (args p).1.2) (args p).2)
  change ContDiffAt ℝ ∞ ((fun u : ℝ × ℝ => template A u.1 u.2) ∘ angularArg) q
  exact ht.contDiffAt.comp (f := angularArg) q (hfst.prodMk hinv)

/-- Joint smoothness in the switch, bias, and angle on the full closed parameter disk. -/
theorem reparametrized_param_smoothOn_all_switches {A : ℝ} (hA : 4*π < A) :
    ContDiffOn ℝ ∞ (fun p : (ℝ × V 2) × ℝ => reparametrized A p.1.1 p.1.2 p.2)
      {p | dot p.1.2 p.1.2 ≤ (1/4 : ℝ)^2} :=
  fun q hq => (reparametrized_param_smoothAt hA q hq).contDiffWithinAt

theorem reparametrized_param_smoothOn {A : ℝ} (hA : 4*π < A) :
    ContDiffOn ℝ ∞ (fun p : (ℝ × V 2) × ℝ => reparametrized A p.1.1 p.1.2 p.2)
      {p | p.1.1 ∈ Icc 0 1 ∧ dot p.1.2 p.1.2 ≤ (1/4 : ℝ)^2} :=
  (reparametrized_param_smoothOn_all_switches hA).mono (fun _ h => h.2)

/-- For fixed parameters the degree-one lift admits a real analytic germ at every angle. -/
theorem angleLift_analyticAt (A s : ℝ) (ℓ : V 2) (x : ℝ) :
    AnalyticAt ℝ (angleLift A s ℓ) x := by
  let Z := mean (fun u => exp (dot ℓ (template A s u)))
  let α := fun z : ℂ => (A : ℂ) * ((1-(s:ℂ))*Complex.cos z + (s:ℂ)*Complex.cos (2*z))
  let f := fun z : ℂ => Complex.exp ((ℓ 0 : ℂ)*Complex.cos (α z) + (ℓ 1 : ℂ)*Complex.sin (α z)) / Z
  have hf : Differentiable ℂ f := by dsimp [f,α]; fun_prop
  have hreal (u : ℝ) : f u = (density A s ℓ u : ℂ) := by
    simp [f, Z, α, density, dot, template, Fin.sum_univ_two, Complex.ofReal_cos,
      Complex.ofReal_sin, Complex.ofReal_exp]
  let R := |x| + 1
  let U := ball (0 : ℂ) R
  obtain ⟨g,hg⟩ := (hf.differentiableOn (s := U)).isExactOn_ball
  have hU (t : ℝ) (ht : |t| < R) : (t : ℂ) ∈ U := by simpa [U, Metric.mem_ball] using ht
  have hx : |x| < R := by dsimp [R]; linarith
  have han : AnalyticAt ℂ g (x : ℂ) := by
    have hd : DifferentiableOn ℂ g U := fun z hz => (hg z hz).differentiableAt.differentiableWithinAt
    exact hd.analyticAt (isOpen_ball.mem_nhds (hU x hx))
  apply (han.re_ofReal.sub (analyticAt_const (v := (g 0).re))).congr
  filter_upwards [IsOpen.mem_nhds (isOpen_lt continuous_abs continuous_const) hx] with y hy
  have hi : ∀ t ∈ uIcc 0 y, HasDerivAt (fun t : ℝ => g t) ((density A s ℓ t : ℝ) : ℂ) t := by
    intro t ht
    have hh : |t| < R := by
      change |y| < R at hy
      rcases mem_uIcc.mp ht with ht | ht
      · rw [abs_of_nonneg ht.1]
        exact ht.2.trans_lt ((le_abs_self _).trans_lt hy)
      · rw [abs_of_nonpos ht.2]
        exact (neg_le_neg ht.1).trans_lt ((neg_le_abs _).trans_lt hy)
    rw [← hreal]
    exact (hg t (hU t hh)).comp_ofReal
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hi
    ((Complex.continuous_ofReal.comp (density_continuous ..)).intervalIntegrable _ _)
  rw [intervalIntegral.integral_ofReal] at h
  exact (congrArg Complex.re h).symm

theorem reparametrized_analyticAt_angle (A s : ℝ) (η : V 2) (θ : ℝ) :
    AnalyticAt ℝ (reparametrized A s η) θ := by
  let ℓ := tilt A s η
  have ht : ∀ u, AnalyticAt ℝ (template A s) u := by
    intro u
    apply analyticAt_pi_iff.mpr
    intro i
    fin_cases i <;> simp [template] <;> fun_prop
  change AnalyticAt ℝ (template A s ∘ invFun (angleLift A s ℓ)) θ
  apply (ht _).comp
  rw [inverse_as_orderIso]
  let h := (angleOrderIso A s ℓ).toHomeomorph.toOpenPartialHomeomorph
  apply h.analyticAt_symm (by simp [h]) (angleLift_analyticAt A s ℓ _)
  exact ((angleLift_hasDerivAt A s ℓ _).hasFDerivAt_equiv (density_pos ..).ne').fderiv

end HyperbolicPlane.Profiles
