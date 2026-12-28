import HyperbolicPlane.BidiskHolomorphy
import HyperbolicPlane.Geometry
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.FDeriv.Measurable

/-! Integrating an entire two-variable kernel against a real parameter, as in
(6.5). Local domination of its values gives domination of each coordinate
derivative by the one-variable Cauchy estimate. -/
noncomputable section
open MeasureTheory Metric Set Filter
open scoped Topology
namespace HyperbolicPlane.Gaussian

private theorem integral_slice {f : Plane → ℂ → ℂ} (hc : Continuous f.uncurry)
    (hf : ∀ u z, DifferentiableAt ℂ (f u) z)
    {p : ℂ} {r : ℝ} (hr : 0 < r) {B : Plane → ℝ} (hB : Integrable B)
    (hb : ∀ u z, z ∈ closedBall p (2*r) → ‖f u z‖ ≤ B u) :
    DifferentiableAt ℂ (fun z => ∫ u, f u z) p := by
  have hm (z : ℂ) : AEStronglyMeasurable (fun u => f u z) volume :=
    (hc.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable
  have hd : AEStronglyMeasurable (fun u => deriv (f u) p) volume :=
    ((measurable_deriv_with_param hc).comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
  have hint := hB.mono' (hm p) (Eventually.of_forall (fun u => hb u p (mem_closedBall_self (by positivity))))
  have hdb (u : Plane) (z : ℂ) (hz : z ∈ ball p r) : ‖deriv (f u) z‖ ≤ B u / r := by
    apply Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr
    · have h : DifferentiableOn ℂ (f u) univ := fun w _ => (hf u w).differentiableWithinAt
      exact h.diffContOnCl_ball (subset_univ _)
    · intro w hw
      have hs : closedBall z r ⊆ closedBall p (2*r) := closedBall_subset_closedBall' (by
        linarith [mem_ball.mp hz])
      exact hb u w (hs (sphere_subset_closedBall hw))
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := fun z u => f u z)
    (F' := fun z u => deriv (f u) z) hr (Eventually.of_forall hm) hint hd
    (Eventually.of_forall hdb) (hB.div_const r) (Eventually.of_forall (fun u z _ => (hf u z).hasDerivAt))).2.differentiableAt

/-- Integration preserves joint holomorphy on every open region of local
integrable domination. Both integration coordinates carry real Lebesgue measure. -/
theorem integral_analytic_of_local_bound {f : Plane → ℂ × ℂ → ℂ}
    (hc : Continuous f.uncurry) (hf : ∀ u z, AnalyticAt ℂ (f u) z)
    {U : Set (ℂ × ℂ)} (hU : IsOpen U)
    (hb : ∀ p ∈ U, ∃ r > (0:ℝ), ∃ B : Plane → ℝ, Integrable B ∧
      ∀ u z, z ∈ closedBall p (2*r) → ‖f u z‖ ≤ B u) :
    AnalyticOnNhd ℂ (fun z => ∫ u, f u z) U := by
  apply Bidisk.analyticOnNhd_of_separately_differentiable hU
  · intro p hp
    obtain ⟨r,hr,B,hB,H⟩ := hb p hp
    apply ContinuousAt.continuousWithinAt
    apply continuousAt_of_dominated (bound := B)
    · exact Eventually.of_forall (fun z => (hc.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable)
    · filter_upwards [closedBall_mem_nhds p (show 0 < 2*r by positivity)] with z hz
      exact Eventually.of_forall (fun u => H u z hz)
    · exact hB
    · exact Eventually.of_forall (fun u => (hf u p).continuousAt)
  · intro p hp
    obtain ⟨r,hr,B,hB,H⟩ := hb p hp
    apply integral_slice (f := fun u z => f u (z,p.2)) (r := r) (B := B) _ _ hr hB
    · intro u z hz
      exact H u _ (by simpa [mem_closedBall,Prod.dist_eq] using hz)
    · exact hc.comp (continuous_fst.prodMk (continuous_snd.prodMk continuous_const))
    · exact fun u z => ((hf u (z,p.2)).comp (f := fun w : ℂ => (w,p.2)) (analyticAt_id.prod analyticAt_const)).differentiableAt
  · intro p hp
    obtain ⟨r,hr,B,hB,H⟩ := hb p hp
    apply integral_slice (f := fun u z => f u (p.1,z)) (r := r) (B := B) _ _ hr hB
    · intro u z hz
      exact H u _ (by simpa [mem_closedBall,Prod.dist_eq] using hz)
    · exact hc.comp (continuous_fst.prodMk (continuous_const.prodMk continuous_snd))
    · exact fun u z => ((hf u (p.1,z)).comp (f := fun w : ℂ => (p.1,w)) (analyticAt_const.prod analyticAt_id)).differentiableAt

end HyperbolicPlane.Gaussian
