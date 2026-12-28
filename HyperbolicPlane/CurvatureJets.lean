import HyperbolicPlane.Gauss

/-! Uniform stability of K det(g) on bounded nondegenerate metric two-jets, §5.1. -/
noncomputable section
open scoped ContDiff
namespace HyperbolicPlane.Gauss

abbrev MetricValue := Fin 2 → Fin 2 → ℝ
abbrev MetricTwoJet := MetricValue × (Fin 2 → MetricValue) × (Fin 2 → Fin 2 → MetricValue)

def twoJet (g : Metric) (p : Plane) : MetricTwoJet :=
  (fun i j => g i j p, fun a i j => partialD a (g i j) p,
    fun a b i j => partialD a (partialD b (g i j)) p)

def determinantJet (J : MetricTwoJet) : ℝ := J.1 0 0 * J.1 1 1 - J.1 0 1^2

private def lowerJet (d : Fin 2 → MetricValue) (i j k : Fin 2) : ℝ :=
  (d i j k + d j i k - d k i j)/2

private def raisedPairJet (J : MetricTwoJet) (den x y a b : ℝ) : ℝ :=
  ((J.1 1 1*x - J.1 0 1*y)/den)*a + ((J.1 0 0*y-J.1 0 1*x)/den)*b

/-- Replace the determinant by its maximum with a fixed positive floor. This
continuous formula agrees with the actual curvature numerator above that floor. -/
def curvatureJet (floor : ℝ) (J : MetricTwoJet) : ℝ :=
  let den := max floor (determinantJet J)
  let l := lowerJet J.2.1
  lowerJet (J.2.2 0) 1 1 0 - lowerJet (J.2.2 1) 0 1 0 -
    raisedPairJet J den (l 0 0 0) (l 0 0 1) (l 1 1 0) (l 1 1 1) +
    raisedPairJet J den (l 0 1 0) (l 0 1 1) (l 0 1 0) (l 0 1 1)

theorem curvatureJet_continuous {floor : ℝ} (h : 0 < floor) : Continuous (curvatureJet floor) := by
  have hd (J : MetricTwoJet) : max floor (determinantJet J) ≠ 0 := (lt_of_lt_of_le h (le_max_left ..)).ne'
  unfold curvatureJet raisedPairJet lowerJet
  have hc : Continuous determinantJet := by unfold determinantJet; fun_prop
  dsimp only
  fun_prop (disch := first | exact hd | exact hd _ | norm_num)

private theorem derivative_lower (g : Metric) {p : Plane} (hg : ∀ i j, ContDiffAt ℝ ∞ (g i j) p)
    (a i j k : Fin 2) :
    partialD a (lower g i j k) p = lowerJet ((twoJet g p).2.2 a) i j k := by
  have hd (l i j : Fin 2) := (DifferentialInverse.smooth_partial (hg i j) l).differentiableAt (by simp)
  let v : Plane := if a=0 then (1,0) else (0,1)
  have he := (((hd i j k).hasFDerivAt.add (hd j i k).hasFDerivAt).sub (hd k i j).hasFDerivAt).const_smul (2:ℝ)⁻¹
  have heq : lower g i j k = (2:ℝ)⁻¹ • (partialD i (g j k) + partialD j (g i k) - partialD k (g i j)) := by
    funext q; simp [lower,div_eq_inv_mul]
  unfold partialD
  rw [heq,he.fderiv]
  simp only [ContinuousLinearMap.sub_apply,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul]
  unfold lowerJet twoJet partialD
  ring

theorem curvatureJet_eq {floor : ℝ} {g : Metric} {p : Plane} (hg : ∀ i j, ContDiffAt ℝ ∞ (g i j) p)
    (h : floor ≤ det g p) : curvatureJet floor (twoJet g p) = curvatureNumerator g p := by
  change floor ≤ determinantJet (twoJet g p) at h
  unfold curvatureJet curvatureNumerator
  rw [max_eq_right h,derivative_lower g hg,derivative_lower g hg]
  rfl

/-! Uniform continuity for scalar observations of bounded finite-dimensional jets. -/
theorem uniform_observation_change {E : Type} [NormedAddCommGroup E] [ProperSpace E] (f : E → ℝ) (hf : Continuous f) {K ε : ℝ} (hε : 0 < ε) :
    ∃ η > (0:ℝ), ∀ x y : E, ‖x‖ ≤ K → ‖y-x‖ ≤ η → |f y-f x| ≤ ε := by
  have hu := (isCompact_closedBall (0:E) (K+1)).uniformContinuousOn_of_continuous hf.continuousOn
  obtain ⟨δ,hδ,H⟩ := Metric.uniformContinuousOn_iff.mp hu ε hε
  let η := min 1 (δ/2)
  have hη : 0 < η := lt_min zero_lt_one (half_pos hδ)
  refine ⟨η,hη,fun x y hx hxy => ?_⟩
  have hx' : x ∈ Metric.closedBall (0:E) (K+1) := by simpa using (show ‖x‖ ≤ K+1 by linarith)
  have hy : y ∈ Metric.closedBall (0:E) (K+1) := by
    have hh := norm_add_le (y-x) x
    rw [sub_add_cancel] at hh
    simpa using (show ‖y‖ ≤ K+1 by linarith [hxy.trans (min_le_left ..)])
  have hd : dist y x < δ := by rw [dist_eq_norm]; exact hxy.trans_lt ((min_le_right ..).trans_lt (half_lt_self hδ))
  exact (H _ hy _ hx' hd).le

/-- Compactness of a closed ball of metric two-jets supplies one tolerance for all
reference points. Both the determinant and the curvature can be controlled this way. -/
theorem uniform_jet_change (f : MetricTwoJet → ℝ) (hf : Continuous f) {K ε : ℝ} (hε : 0 < ε) :
    ∃ η > (0:ℝ), ∀ x y : MetricTwoJet, ‖x‖ ≤ K → ‖y-x‖ ≤ η → |f y-f x| ≤ ε :=
  uniform_observation_change f hf hε

/-- All entries of a metric two-jet are among the indicated coordinate derivatives. -/
theorem norm_twoJet_le_of_mixed (g : Metric) (p : Plane) (hg : ∀ i j, ContDiffAt ℝ ∞ (g i j) p)
    {K : ℝ} (hK : 0 ≤ K)
    (h : ∀ (i j : Fin 2) (a b : Fin 3), |mixedD a.val b.val (g i j) p| ≤ K) :
    ‖twoJet g p‖ ≤ K := by
  have hval (v : MetricValue) (hv : ∀ i j, ‖v i j‖ ≤ K) : ‖v‖ ≤ K :=
    (pi_norm_le_iff_of_nonneg hK).mpr fun i => (pi_norm_le_iff_of_nonneg hK).mpr (hv i)
  have hfst (a i j : Fin 2) : ‖partialD a (g i j) p‖ ≤ K := by
    fin_cases a
    · exact h i j 1 0
    · exact h i j 0 1
  have hsnd (a b i j : Fin 2) : ‖partialD a (partialD b (g i j)) p‖ ≤ K := by
    fin_cases a <;> fin_cases b
    · exact h i j 2 0
    · exact h i j 1 1
    · rw [DifferentialInverse.partial_commute (hg i j)]; exact h i j 1 1
    · exact h i j 0 2
  refine max_le (hval _ (fun i j => h i j 0 0)) (max_le ?_ ?_)
  · exact (pi_norm_le_iff_of_nonneg hK).mpr fun a => hval _ (hfst a)
  · exact (pi_norm_le_iff_of_nonneg hK).mpr fun a => (pi_norm_le_iff_of_nonneg hK).mpr fun b => hval _ (hsnd a b)

theorem twoJet_sub {g m : Metric} (hg : ∀ i j, ContDiff ℝ ∞ (g i j)) (hm : ∀ i j, ContDiff ℝ ∞ (m i j)) (p : Plane) :
    twoJet (fun i j => g i j - m i j) p = twoJet g p - twoJet m p := by
  have sub (a : Fin 2) (f v : Plane → ℝ) (hf : ContDiff ℝ ∞ f) (hv : ContDiff ℝ ∞ v) :
      partialD a (f-v) = partialD a f - partialD a v := by
    funext q
    simp only [partialD,fderiv_sub (hf.differentiable (by simp) q) (hv.differentiable (by simp) q),
      ContinuousLinearMap.sub_apply,Pi.sub_apply]
  have hd (g : Metric) (h : ∀ i j, ContDiff ℝ ∞ (g i j)) (a i j : Fin 2) :
      ContDiff ℝ ∞ (partialD a (g i j)) := ((h i j).fderiv_right (by simp)).clm_apply contDiff_const
  unfold twoJet
  simp only [sub _ _ _ (hg _ _) (hm _ _),sub _ _ _ (hd _ hg ..) (hd _ hm ..)]
  rfl

end HyperbolicPlane.Gauss
