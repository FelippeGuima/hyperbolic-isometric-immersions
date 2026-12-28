import HyperbolicSpace.WarpBounds
import HyperbolicSpace.WarpEnds
import HyperbolicSpace.WarpSymmetry

/-!
# The warped annulus

The smallness conditions are simultaneous in the iterated filter: choose a
long transition, then decrease its warp. Work in ruling coordinates until
the correction has converged. The final change of angle puts the metric
in the diagonal coordinates needed by the strip.
-/

noncomputable section
open Filter Set
open scoped ContDiff Real Topology

namespace HyperbolicSpace.Warp
open Annulus Ribbon Blocks

theorem corrected (B : ℝ) {δ : ℝ} (hδ : 0 < δ)
    (hD : ∀ l ∈ Icc (0 : ℝ) (π / 2), ∀ p, 1 / 2 ≤ jac δ l p) :
    ∀ᶠ t in regime, ∃ F : Surface, ContDiff ℝ ∞ F ∧ IsPeriodic F ∧
      Annulus.metric F = target B δ t ∧
      ∀ u ∈ collars t, ∀ θ, F (u,θ) = (initial δ t + adjust B δ t) (u,θ) := by
  obtain ⟨⟨M,hM⟩,hf⟩ := flat_error hδ hD
  apply family_correction (controlled_initial δ) (small_adjust B δ) hM (target_error B δ hf)
  filter_upwards [eventually_width,radicand_pos B,(small_adjust B δ).controlled.smooth]
    with t ht hr hs
  exact compatible B δ t ((contDiff_slow δ (path_smooth t)).add hs) (collar_exact ht.1 hδ hr)

theorem eventually_core (B : ℝ) {δ : ℝ} (hδ : 0 < δ)
    (hD : ∀ l ∈ Icc (0 : ℝ) (π / 2), ∀ p, 1 / 2 ≤ jac δ l p) :
    ∀ᶠ t in regime, Core B t.2 δ (width t) := by
  filter_upwards [eventually_width, corrected B hδ hD] with t ht hf
  obtain ⟨F,hs,hp,hm,he⟩ := hf
  have hθ : ContDiff ℝ ∞ (phase δ t) := contDiff_angle δ (path_smooth t)
  have hd : ∀ p, 1/2 ≤ da (phase δ t) p :=
    da_angle_lower_bound hD (path_smooth t) (path_range t)
  exact ⟨F ∘ unshear (phase δ t), hs.comp (contDiff_unshear hθ hd),
    periodic_comp_unshear hθ hd (angle_shift δ (path t)) hp,
    unshear_metric B δ t ht.2 hd F hs hm, core_ends ht.1 hδ he⟩

theorem canCore : CanCore := by
  intro B _
  obtain ⟨δ,hδ,hD⟩ := exists_uniform_jac
  have he := eventually_core B hδ hD
  rw [regime, eventually_curry_iff] at he
  obtain ⟨T,ht,hu⟩ := (he.and (eventually_gt_atTop 0)).exists
  exact ⟨δ,3*T,hδ,by positivity,ht⟩

end HyperbolicSpace.Warp
