import HyperbolicSpace.Definitions
import Manuscript.Preliminaries.Variation

/- The shared definitions for this module are in HyperbolicSpace.Definitions. -/

/-! The curvature and shortness identities on arbitrary coordinate patches in §2. -/

noncomputable section
open Filter Set
open scoped ContDiff Topology RealInnerProductSpace
namespace HyperbolicPlane.Preliminaries

open Gauss (induced lower secondForm curvatureNumerator)
open DifferentialInverse (smooth_partial partial_commute)
open private Gauss.normal_pair Gauss.partial_inner from HyperbolicPlane.Gauss

/-- Gauss's equation at a point on any open smooth coordinate patch. -/
theorem gauss_equation {F : Surface} {U : Set Plane} {p : Plane}
    (ho : IsOpen U) (hp : p ∈ U) (hF : ContDiffOn ℝ ∞ F U)
    (hi : Function.Injective (fderiv ℝ F p)) :
    gaussianCurvature (induced F) p * (gram F p).det =
      ⟪secondForm F p 0 0, secondForm F p 1 1⟫ - ‖secondForm F p 0 1‖^2 := by
  have hd := (gram_det_pos hi).ne'
  have hf := hF.contDiffAt (ho.mem_nhds hp)
  have he (i j k : Fin 2) : lower (induced F) i j k =ᶠ[𝓝 p]
      fun q => ⟪partialD i (partialD j F) q, partialD k F q⟫ :=
    eventually_of_mem (ho.mem_nhds hp) fun _ hq =>
      Gauss.lower_induced (hF.contDiffAt (ho.mem_nhds hq)) i j k
  have hc (a i j k : Fin 2) : partialD a (lower (induced F) i j k) p =
      partialD a (fun q => ⟪partialD i (partialD j F) q, partialD k F q⟫) p := by
    unfold partialD
    rw [(he i j k).fderiv_eq]
    rfl
  rw [gaussianCurvature, gram_det, div_mul_cancel₀ _ hd, ← real_inner_self_eq_norm_sq]
  simp only [curvatureNumerator, hc, Gauss.lower_induced hf, secondForm, Gauss.normal_pair hd,
    Gauss.partial_inner (smooth_partial (smooth_partial hf _) _) (smooth_partial hf _)]
  rw [partial_commute (smooth_partial hf 1) 0 1, partial_commute hf 1 0,
    real_inner_comm (partialD 1 (partialD 1 F) p) (partialD 0 (partialD 0 F) p)]
  ring

theorem quadraticForm_metric (F : Surface) (p : Plane) (v : Plane) :
    quadraticForm (metricEntries F p) v = ‖fderiv ℝ F p v‖^2 := by
  rw [← real_inner_self_eq_norm_sq, differential_apply]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
  simp [quadraticForm, metricEntries, real_inner_comm]
  ring

theorem shortOn_iff (U : Set Plane) (F : Surface) (g : Tensor) :
    ShortOn U F g ↔ ∀ p ∈ U, ∀ v, 0 ≤ quadraticForm (g p - metricEntries F p) v := by
  have h (p : Plane) (v : Plane) :
      quadraticForm (g p - metricEntries F p) v =
        quadraticForm (g p) v - ‖fderiv ℝ F p v‖^2 := by
    rw [← quadraticForm_metric]
    simp only [quadraticForm, Pi.sub_apply]
    ring
  simp only [h, sub_nonneg]
  rfl

end HyperbolicPlane.Preliminaries
