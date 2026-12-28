import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Topology.ContinuousMap.Units
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
import Mathlib.MeasureTheory.Integral.Prod

/-! Joint holomorphy from continuity and coordinatewise complex differentiability.
The proof represents the function on a smaller bidisk by two Cauchy integrals. -/

open Set Metric MeasureTheory Complex
open scoped Topology

noncomputable section

namespace HyperbolicPlane
namespace Bidisk

private abbrev Angle := Icc (0 : ℝ) (2 * Real.pi)
private abbrev Torus := Angle × Angle
attribute [local instance] Measure.Subtype.measureSpace

private local instance : IsFiniteMeasure (volume : Measure Angle) where
  measure_univ_lt_top := by
    rw [Measure.Subtype.volume_univ measurableSet_Icc.nullMeasurableSet]
    exact isCompact_Icc.measure_lt_top

private abbrev Area : Measure Torus :=
  (volume : Measure Angle).prod (volume : Measure Angle)

/-- Integration of continuous boundary data, as a complex-linear map. -/
private def integralMap : C(Torus, ℂ) →L[ℂ] ℂ :=
  (L1.integralCLM' ℂ).comp (ContinuousMap.toLp 1 Area ℂ)

private lemma integralMap_apply (g : C(Torus, ℂ)) :
    integralMap g = ∫ t, ∫ s, g (t,s) := by
  change (L1.integralCLM' ℂ) (ContinuousMap.toLp 1 Area ℂ g) = _
  have e : (L1.integralCLM' ℂ) (ContinuousMap.toLp 1 Area ℂ g) =
      L1.integral (ContinuousMap.toLp 1 Area ℂ g) := by
    rw [L1.integral_eq]
    rfl
  rw [e, L1.integral_eq_integral]
  calc
    _ = ∫ u, g u ∂Area := integral_congr_ae (ContinuousMap.coeFn_toLp Area g)
    _ = _ := integral_prod g (g.continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace g))

private def weight (r : ℝ) (t : ℝ) : ℂ :=
  (2 * Real.pi * I : ℂ)⁻¹ * (circleMap 0 r t * I)

/-- The normalized Cauchy formula in the angular parameter. -/
private lemma cauchy (f : ℂ → ℂ) {c z : ℂ} {r : ℝ}
    (hc : DiffContOnCl ℂ f (ball c r)) (hz : z ∈ ball c r) :
    (∫ t : Angle, (weight r t * (circleMap c r t - z)⁻¹) * f (circleMap c r t)) = f z := by
  rw [integral_subtype measurableSet_Icc
    (fun t ↦ (weight r t * (circleMap c r t - z)⁻¹) * f (circleMap c r t))]
  have h := hc.two_pi_i_inv_smul_circleIntegral_sub_inv_smul hz
  rw [circleIntegral_def_Icc] at h
  simp only [smul_eq_mul, deriv_circleMap] at h
  rw [← h, ← integral_const_mul]
  exact integral_congr_ae (Filter.Eventually.of_forall (fun _ ↦ by unfold weight; ring))

private def denom (b : C(Torus, ℂ)) (z : ℂ) : C(Torus, ℂ) :=
  b - z • (1 : C(Torus, ℂ))

private def kernel (b : C(Torus, ℂ)) (z : ℂ) : C(Torus, ℂ) :=
  Ring.inverse (denom b z)

private lemma kernel_unit (b : C(Torus, ℂ)) {z : ℂ} (h : ∀ u, b u ≠ z) :
    IsUnit (denom b z) := by
  apply (ContinuousMap.isUnit_iff_forall_ne_zero _).mpr
  simpa [denom, sub_ne_zero] using h

private lemma analyticAt_kernel (b : C(Torus, ℂ)) {z : ℂ} (h : ∀ u, b u ≠ z) :
    AnalyticAt ℂ (kernel b) z := by
  exact (analyticOnNhd_inverse _ (kernel_unit b h)).comp
    (analyticAt_const.sub (analyticAt_id.smul analyticAt_const))

private lemma kernel_apply (b : C(Torus, ℂ)) {z : ℂ} (h : ∀ u, b u ≠ z) (u : Torus) :
    kernel b z u = (b u - z)⁻¹ := by
  have e := DFunLike.congr_fun (Ring.inverse_mul_cancel (denom b z) (kernel_unit b h)) u
  change (kernel b z u) * (b u - z * 1) = 1 at e
  simpa using (eq_inv_of_mul_eq_one_left (by simpa using e : kernel b z u * (b u - z) = 1))

/-- Two-variable form of the continuous separate-holomorphy theorem on open sets. -/
theorem analyticOnNhd_of_separately_differentiable {U : Set (ℂ × ℂ)} (hU : IsOpen U)
    {f : ℂ × ℂ → ℂ} (hc : ContinuousOn f U)
    (h₁ : ∀ p ∈ U, DifferentiableAt ℂ (fun z ↦ f (z, p.2)) p.1)
    (h₂ : ∀ p ∈ U, DifferentiableAt ℂ (fun z ↦ f (p.1, z)) p.2) :
    AnalyticOnNhd ℂ f U := by
  intro p hp
  obtain ⟨r, hr, hsub⟩ := nhds_basis_closedBall.mem_iff.mp (hU.mem_nhds hp)
  rw [← closedBall_prod_same p.1 p.2] at hsub
  let b₁ : C(Torus, ℂ) := ⟨fun t ↦ circleMap p.1 r t.1, by fun_prop⟩
  let b₂ : C(Torus, ℂ) := ⟨fun t ↦ circleMap p.2 r t.2, by fun_prop⟩
  let w₁ : C(Torus, ℂ) := ⟨fun t ↦ weight r t.1, by unfold weight; fun_prop⟩
  let w₂ : C(Torus, ℂ) := ⟨fun t ↦ weight r t.2, by unfold weight; fun_prop⟩
  have hb₁ (t : Torus) : b₁ t ∈ closedBall p.1 r :=
    circleMap_mem_closedBall _ hr.le _
  have hb₂ (t : Torus) : b₂ t ∈ closedBall p.2 r :=
    circleMap_mem_closedBall _ hr.le _
  let b : C(Torus, ℂ) := ⟨fun t ↦ f (b₁ t, b₂ t),
    hc.comp_continuous (b₁.continuous.prodMk b₂.continuous)
      (fun t ↦ hsub ⟨hb₁ t, hb₂ t⟩)⟩
  let F (q : ℂ × ℂ) := integralMap ((w₁ * kernel b₁ q.1) * ((w₂ * kernel b₂ q.2) * b))
  -- Each denominator is invertible in the Banach algebra of continuous boundary functions.
  have hK₁ := analyticAt_kernel b₁ (z := p.1)
    (fun t ↦ circleMap_ne_mem_ball (mem_ball_self hr) (t.1 : ℝ))
  have hK₂ := analyticAt_kernel b₂ (z := p.2)
    (fun t ↦ circleMap_ne_mem_ball (mem_ball_self hr) (t.2 : ℝ))
  have hF : AnalyticAt ℂ F p :=
    (integralMap.analyticAt _).comp <|
      (analyticAt_const.mul (hK₁.comp analyticAt_fst)).mul
        ((analyticAt_const.mul (hK₂.comp analyticAt_snd)).mul analyticAt_const)
  apply hF.congr
  -- The two one-variable formulas identify the integral with f throughout the open bidisk.
  filter_upwards [(isOpen_ball.prod isOpen_ball).mem_nhds
    (show p ∈ ball p.1 r ×ˢ ball p.2 r from ⟨mem_ball_self hr, mem_ball_self hr⟩)]
    with q hq
  have hn₁ (u : Torus) : b₁ u ≠ q.1 := circleMap_ne_mem_ball hq.1 _
  have hn₂ (u : Torus) : b₂ u ≠ q.2 := circleMap_ne_mem_ball hq.2 _
  have hx (y : ℂ) (hy : y ∈ closedBall p.2 r) :
      DiffContOnCl ℂ (fun z ↦ f (z, y)) (ball p.1 r) := by
    constructor
    · exact fun x hx ↦ (h₁ (x,y) (hsub ⟨ball_subset_closedBall hx,hy⟩)).differentiableWithinAt
    · exact hc.comp (continuous_id.prodMk continuous_const).continuousOn
        (fun x hx ↦ hsub ⟨closure_ball_subset_closedBall hx,hy⟩)
  have hy (x : ℂ) (hx' : x ∈ closedBall p.1 r) :
      DiffContOnCl ℂ (fun z ↦ f (x, z)) (ball p.2 r) := by
    constructor
    · exact fun y hy ↦ (h₂ (x,y) (hsub ⟨hx',ball_subset_closedBall hy⟩)).differentiableWithinAt
    · exact hc.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun y hy ↦ hsub ⟨hx',closure_ball_subset_closedBall hy⟩)
  change integralMap _ = f q
  rw [integralMap_apply]
  simp only [ContinuousMap.mul_apply, kernel_apply b₁ hn₁, kernel_apply b₂ hn₂]
  change (∫ t : Angle, ∫ s : Angle,
    (weight r t * (circleMap p.1 r t - q.1)⁻¹) *
    ((weight r s * (circleMap p.2 r s - q.2)⁻¹) *
    f (circleMap p.1 r t, circleMap p.2 r s))) = f q
  simp_rw [integral_const_mul]
  have hinner (t : Angle) := cauchy _ (hy (circleMap p.1 r t)
    (circleMap_mem_closedBall _ hr.le _)) hq.2
  simpa only [hinner] using (cauchy _ (hx q.2 (ball_subset_closedBall hq.2)) hq.1)

end Bidisk
end HyperbolicPlane

