import HyperbolicPlane.TubeDisplacement

/-! The sum of the omitted oscillations and the allowed Euclidean perturbation in (4.3). -/
noncomputable section
open scoped ContDiff
namespace HyperbolicPlane.Profiles

def ambientCoordinates : Ambient ≃L[ℝ] V 4 :=
  PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ)

def tubeError (g : Geometry) (L N : ℕ) (H : Surface) : Plane → V 4 :=
  oscillationTail g L N 2 + ambientCoordinates ∘ H

theorem tubeError_diff (g : Geometry) (hg : Admissible g.seed g.speed g.c g.E) (L N : ℕ)
    {H : Surface} (hH : ContDiff ℝ 1 H) : Differentiable ℝ (tubeError g L N H) :=
  ((oscillationTail_smooth g hg L N 2).differentiable (by simp)).add
    (ambientCoordinates.differentiable.comp (hH.differentiable le_rfl))

theorem tubeError_bounds (g : Geometry) (hg : Admissible g.seed g.speed g.c g.E) {η : ℝ} (hη : 0 < η) :
    ∃ ε > (0:ℝ), ∀ L : ℕ, ∃ n ≥ 1, ∀ N ≥ n, ∀ H : Surface, ContDiff ℝ 1 H → Tolerated ε H →
      ∀ p, ‖tubeError g L N H p‖ + ‖fderiv ℝ (tubeError g L N H) p‖ ≤ η/Real.cosh p.1^2 := by
  let A := ambientCoordinates.toContinuousLinearMap
  let ε := η/(2*(‖A‖+1))
  have hε : 0 < ε := by dsimp [ε]; positivity
  refine ⟨ε,hε,fun L => ?_⟩
  obtain ⟨K,hK,h⟩ := higherWave_bounds g hg L
  obtain ⟨n,hn⟩ := exists_nat_gt (2*K/η)
  refine ⟨n+1,by omega,fun N hN H hH htol p => ?_⟩
  have hN' : 1 ≤ N := by omega
  have hn' : (0:ℝ) < N := by exact_mod_cast (zero_lt_one.trans_le hN')
  have hnN : (n:ℝ) ≤ N := by exact_mod_cast (show n ≤ N by omega)
  have hK' : K/N ≤ η/2 := by
    apply (div_le_iff₀ hn').mpr
    linarith only [(div_lt_iff₀ hη).mp hn, mul_le_mul_of_nonneg_left hnN hη.le]
  have hA : ‖A‖*ε ≤ η/2 := by
    have hh : (2*(‖A‖+1))*ε = η := by dsimp [ε]; field_simp
    linarith
  let W := oscillationTail g L N 2
  have hW := (oscillationTail_smooth g hg L N 2).differentiable (by simp) p
  have hH' := hH.differentiable (by simp) p
  have he : HasFDerivAt (tubeError g L N H) (fderiv ℝ W p + A.comp (fderiv ℝ H p)) p :=
    hW.hasFDerivAt.add (A.hasFDerivAt.comp p hH'.hasFDerivAt)
  have hdir : ‖H p‖+‖fderiv ℝ H p‖ ≤ ε/Real.cosh p.1^2 :=
    (add_le_add_left (plane_operator_bound (fderiv ℝ H p)) _).trans (by simpa only [add_assoc] using htol p)
  rw [he.fderiv]
  change ‖W p + A (H p)‖ + _ ≤ _
  calc
    _ ≤ (‖W p‖+‖fderiv ℝ W p‖)+‖A‖*(‖H p‖+‖fderiv ℝ H p‖) := by
      have hv := (norm_add_le (W p) (A (H p))).trans (add_le_add_left (A.le_opNorm _) _)
      have hd := (norm_add_le (fderiv ℝ W p) _).trans (add_le_add_left (A.opNorm_comp_le (fderiv ℝ H p)) _)
      linarith only [hv,hd]
    _ ≤ K/N/Real.cosh p.1^2 + ‖A‖*(ε/Real.cosh p.1^2) :=
      add_le_add (h N hN' p) (mul_le_mul_of_nonneg_left hdir (norm_nonneg A))
    _ = (K/N+‖A‖*ε)/Real.cosh p.1^2 := by ring
    _ ≤ _ := div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)

end HyperbolicPlane.Profiles
