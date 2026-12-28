import HyperbolicSpace.Definitions
import Manuscript.Preliminaries.NormalRank
import HyperbolicPlane.Newton

/- The shared definitions for this module are in HyperbolicSpace.Definitions. -/

/-! First variation, quadratic error and Gram inversion for a coordinate patch in §2. -/

noncomputable section
open scoped RealInnerProductSpace Matrix
namespace HyperbolicPlane.Preliminaries

open Gauss (induced normalPart)

variable {F V : Surface} {p : Plane}

private theorem inner_expand (u v x y : Ambient) (t : ℝ) :
    ⟪u + t • x, v + t • y⟫ = ⟪u,v⟫ + t * (⟪u,y⟫ + ⟪v,x⟫) + t^2 * ⟪x,y⟫ := by
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
  rw [real_inner_comm v x]
  ring

theorem metric_polynomial (hF : DifferentiableAt ℝ F p) (hV : DifferentiableAt ℝ V p) (t : ℝ) :
    metricEntries (F + t • V) p =
      metricEntries F p + t • metricVariation F V p + t^2 • metricEntries V p := by
  have ht (i : Fin 2) : partialD i (F + t • V) p = partialD i F p + t • partialD i V p := by
    unfold partialD
    rw [fderiv_add hF (hV.const_smul t),
      congrFun (fderiv_const_smul_of_field (𝕜 := ℝ) (f := V) t) p]
    rfl
  ext i
  fin_cases i <;>
    simp [metricEntries, metricVariation, ht, inner_expand, two_mul]

/-- The derivative of the metric along F + tV is the three-entry first variation. -/
theorem first_variation (hF : DifferentiableAt ℝ F p) (hV : DifferentiableAt ℝ V p) :
    HasDerivAt (fun t : ℝ => metricEntries (F + t • V) p) (metricVariation F V p) 0 := by
  simp_rw [metric_polynomial hF hV]
  have h := hasDerivAt_id' (0 : ℝ)
  simpa using (((hasDerivAt_const (0 : ℝ) (metricEntries F p)).add
    (h.smul_const (metricVariation F V p))).add ((h.pow 2).smul_const (metricEntries V p)))

theorem quadratic_residual (g : Tensor) (hF : DifferentiableAt ℝ F p)
    (hV : DifferentiableAt ℝ V p) (h : metricVariation F V p = g p - metricEntries F p) :
    g p - metricEntries (F + V) p = -metricEntries V p :=
  newton_metric_residual g F V p hF hV h

theorem gram_det (F : Surface) (p : Plane) :
    (gram F p).det = Gauss.det (induced F) p := by
  simp only [gram, Matrix.det_fin_two, Matrix.gram_apply, Gauss.det, induced]
  rw [real_inner_comm (partialD 0 F p) (partialD 1 F p), sq]

theorem raised_inverse (F : Surface) (p : Plane) (w : Covector) :
    ![(raised F p w).1, (raised F p w).2] = (gram F p)⁻¹ *ᵥ w := by
  rw [Matrix.inv_def, gram_det, Ring.inverse_eq_inv, Matrix.adjugate_fin_two]
  ext i
  fin_cases i <;>
    simp [raised, Gauss.raise, induced, gram, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      real_inner_comm] <;> ring

theorem lift_sum (F : Surface) (p : Plane) (w : Covector) :
    lift F p w = ∑ i, ((gram F p)⁻¹ *ᵥ w) i • partialD i F p := by
  rw [← raised_inverse, Fin.sum_univ_two]
  exact differential_apply F p (raised F p w)

theorem lower_differential (F : Surface) (p : Plane) (z : Plane) :
    lowerVec F p (fderiv ℝ F p z) = gram F p *ᵥ ![z.1, z.2] := by
  ext i
  rw [differential_apply]
  simp only [lowerVec, inner_add_left, real_inner_smul_left]
  simp [gram, Matrix.mulVec, dotProduct, Fin.sum_univ_two, real_inner_comm, mul_comm]

theorem lower_lift (hi : Function.Injective (fderiv ℝ F p)) (w : Covector) :
    lowerVec F p (lift F p w) = w := by
  have hu : IsUnit (gram F p).det := by
    rw [gram_det]
    exact isUnit_iff_ne_zero.mpr (gram_det_pos hi).ne'
  rw [lift, lower_differential, raised_inverse, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ hu, Matrix.one_mulVec]

theorem normal_decomposition (F : Surface) (p : Plane) (v : Ambient) :
    v = lift F p (lowerVec F p v) + normalPart F p v := by
  rw [lift, differential_apply]
  unfold normalPart raised lowerVec
  simp

theorem lower_add_normal (hi : Function.Injective (fderiv ℝ F p))
    (w : Covector) (v : Ambient) (hv : v ∈ normal F p) :
    lowerVec F p (lift F p w + v) = w := by
  ext i
  exact (inner_add_left _ _ _).trans <| by
    rw [(mem_normal F p v).mp hv i, add_zero]
    exact congrFun (lower_lift hi w) i

theorem normalPart_add_normal (hi : Function.Injective (fderiv ℝ F p))
    (w : Covector) (v : Ambient) (hv : v ∈ normal F p) :
    normalPart F p (lift F p w + v) = v := by
  have h := normal_decomposition F p (lift F p w + v)
  rw [lower_add_normal hi w v hv] at h
  exact (add_left_cancel h).symm

end HyperbolicPlane.Preliminaries
