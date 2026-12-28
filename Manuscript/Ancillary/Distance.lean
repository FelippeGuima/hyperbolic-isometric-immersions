import HyperbolicSpace.Definitions
import Manuscript.Ancillary.Length
import Manuscript.Join.Convergence

/- The shared definitions for this module are in HyperbolicSpace.Definitions. -/

/-! Path metric on the horospherical model. Each admissible length is a
finite sum of lengths of C¹ pieces on the unit interval, traversed in
either orientation. The infimum is a metric by the coordinate estimates. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open Set Filter Topology
open scoped ContDiff
open HyperbolicSpace
namespace Manuscript.Intrinsic

variable {r : ℕ}

theorem segment_deriv (p q : Point r) (s : ℝ) : deriv (segment p q) s = q-p := by
  simpa only [one_smul] using (((hasDerivAt_id' s).smul_const (q-p)).const_add p).deriv

theorem dist_model (p q : Model r) :
    dist p q = sInf {d | Route p.coord q.coord d} := rfl

theorem segment_small (p : Point r) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ q in 𝓝 p, distance p q < ε := by
  have hc : Continuous (fun z : Point r × ℝ => speed (segment p z.1) z.2) := by
    simp only [speed,segment_deriv,metric,segment]
    fun_prop
  have hu : ∀ᶠ q in 𝓝 p, ∀ s ∈ Icc (0:ℝ) 1, speed (segment p q) s < ε/2 := by
    apply Join.uniform_at_compact isCompact_Icc (fun z => speed (segment p z.1) z.2 < ε/2)
    intro s _
    exact (hc.continuousAt (x := (p,s))).eventually (gt_mem_nhds
      (show speed (segment p p) s < ε/2 by simp [speed,segment_deriv,metric,hε]))
  filter_upwards [hu] with q hq
  apply lt_of_le_of_lt (distance_le (segment_route p q))
  have h := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) zero_le_one
    ((speed_continuous (segment_smooth p q)).intervalIntegrable ..)
    (intervalIntegrable_const (c := ε/2)) (fun s hs => (hq s hs).le)
  exact h.trans_lt (by simpa using half_lt_self hε)

end Manuscript.Intrinsic
