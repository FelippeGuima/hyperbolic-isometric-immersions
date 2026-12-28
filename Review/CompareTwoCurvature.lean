import Review.CompareTwoConnection

/-! Curvature from derivatives of the raised Christoffel symbols agrees with the
manuscript's expression in first-kind symbols. This is a computation in the
metric coefficients and does not invoke either Gauss equation. -/

noncomputable section
open Filter
open scoped RealInnerProductSpace ContDiff Topology
namespace HyperbolicPlane.Preliminaries.TwoComparison
open IndependentTwo (Domain pd)
open Gauss (induced lower secondForm)
open DifferentialInverse (SmoothAt smooth_partial)
open private Gauss.raise_spec from HyperbolicPlane.Gauss
open private DifferentialInverse.partial_add DifferentialInverse.partial_mul
  from HyperbolicPlane.DifferentialInverse

variable {F : Surface} {p : Plane} {x : Domain}

private theorem induced_symm (F : Surface) (i j : Fin 2) :
    induced F i j = induced F j i :=
  funext fun _ => real_inner_comm _ _

private theorem christoffel_symm (F : Surface) (p : Plane) :
    christoffel F p 1 0 = christoffel F p 0 1 := by
  unfold christoffel
  congr 1
  funext k
  rw [lower, lower, induced_symm F 1 0, add_comm]

private theorem metric_derivative (F : Surface) (p : Plane) (i k : Fin 2) :
    partialD i (induced F 0 k) p =
      lower (induced F) i 0 k p + lower (induced F) i k 0 p := by
  simp only [lower]
  rw [induced_symm F k 0]
  ring

private theorem lower_eq (hd : Gauss.det (induced F) p ≠ 0) (i j k : Fin 2) :
    lower (induced F) i j k p =
      induced F 0 k p * (christoffel F p i j).1 +
        induced F 1 k p * (christoffel F p i j).2 := by
  have he := Gauss.raise_spec hd (lower (induced F) i j 0 p) (lower (induced F) i j 1 p)
  rw [mul_comm, mul_comm (induced F 1 k p)]
  fin_cases k
  · change lower (induced F) i j 0 p = (christoffel F p i j).1 * induced F 0 0 p +
      (christoffel F p i j).2 * induced F 1 0 p
    rw [induced_symm F 1 0]
    exact he.1.symm
  · exact he.2.symm

private theorem smooth_christoffel (hF : ContDiffAt ℝ ∞ F p)
    (hi : Function.Injective (fderiv ℝ F p)) (i j : Fin 2) :
    ContDiffAt ℝ ∞ (fun q => christoffel F q i j) p := by
  apply smooth_raised hF hi (w := fun q k => lower (induced F) i j k q)
  exact contDiffAt_pi.mpr fun k => (((smooth_partial (smooth_induced hF j k) i).add
    (smooth_partial (smooth_induced hF i k) j)).sub
    (smooth_partial (smooth_induced hF i j) k)).div_const _

private theorem lower_derivative (hF : ContDiffAt ℝ ∞ F p)
    (hi : Function.Injective (fderiv ℝ F p)) (a i j : Fin 2) :
    partialD a (lower (induced F) i j 0) p =
      (induced F 0 0 p * partialD a (fun q => (christoffel F q i j).1) p +
       (christoffel F p i j).1 * partialD a (induced F 0 0) p) +
      (induced F 0 1 p * partialD a (fun q => (christoffel F q i j).2) p +
       (christoffel F p i j).2 * partialD a (induced F 0 1) p) := by
  have hd : SmoothAt (Gauss.det (induced F)) p :=
    ((smooth_induced hF 0 0).mul (smooth_induced hF 1 1)).sub ((smooth_induced hF 0 1).pow 2)
  have h := smooth_christoffel hF hi i j
  let u : Plane → ℝ := fun q => (christoffel F q i j).1
  let v : Plane → ℝ := fun q => (christoffel F q i j).2
  have hu : SmoothAt u p := h.fst
  have hv : SmoothAt v p := h.snd
  have hg := smooth_induced hF 0 0
  have hh := smooth_induced hF 0 1
  have he : lower (induced F) i j 0 =ᶠ[𝓝 p] induced F 0 0 * u + induced F 0 1 * v := by
    filter_upwards [hd.continuousAt.eventually_ne (gram_det_pos hi).ne'] with q hq
    rw [lower_eq hq, induced_symm F 1 0]
    rfl
  have he' : partialD a (lower (induced F) i j 0) p =
      partialD a (induced F 0 0 * u + induced F 0 1 * v) p :=
    congrArg (fun L : Plane →L[ℝ] ℝ => L (if a = 0 then (1,0) else (0,1))) he.fderiv_eq
  rw [he', DifferentialInverse.partial_add a (f := induced F 0 0 * u) (g := induced F 0 1 * v)
      (hg.mul hu) (hh.mul hv),
    DifferentialInverse.partial_mul a hg hu, DifferentialInverse.partial_mul a hh hv]

private theorem gamma_pd (F : Surface) (x : Domain) (a k i j : Fin 2) :
    pd a (fun y => IndependentTwo.gamma (IndependentTwo.metric (F ∘ xy)) y k i j) x =
      partialD a (fun q => coord (christoffel F q i j) k) (xy x) := by
  have he : (fun y => IndependentTwo.gamma (IndependentTwo.metric (F ∘ xy)) y k i j) =
      (fun q => coord (christoffel F q i j) k) ∘ xy := funext fun y => gamma_eq F y k i j
  rw [he, pd_eq]

private theorem raisedPair_eq (F : Surface) (p : Plane) (i j k l : Fin 2) :
    Gauss.raisedPair (induced F) p (lower (induced F) i j 0 p)
      (lower (induced F) i j 1 p) (lower (induced F) k l 0 p) (lower (induced F) k l 1 p) =
    (christoffel F p i j).1 * lower (induced F) k l 0 p +
      (christoffel F p i j).2 * lower (induced F) k l 1 p := rfl

private theorem metric_apply (F : Surface) (x : Domain) (i j : Fin 2) :
    IndependentTwo.metric (F ∘ xy) x i j = induced F i j (xy x) := by
  simp [IndependentTwo.metric, pd_eq, induced]

set_option maxHeartbeats 800000 in
theorem curvatureNumerator_eq (hF : ContDiffAt ℝ ∞ F (xy x))
    (hi : Function.Injective (fderiv ℝ F (xy x))) :
    (∑ k : Fin 2, IndependentTwo.metric (F ∘ xy) x k 0 *
      IndependentTwo.curvatureComponent (IndependentTwo.metric (F ∘ xy)) x k) =
    Gauss.curvatureNumerator (induced F) (xy x) := by
  simp only [Fin.sum_univ_two, IndependentTwo.curvatureComponent, gamma_pd,
    Gauss.curvatureNumerator, raisedPair_eq, lower_derivative hF hi]
  simp only [metric_apply, gamma_eq, metric_derivative, lower_eq (gram_det_pos hi).ne',
    induced_symm F 1 0, christoffel_symm F (xy x)]
  simp [coord]
  ring

theorem gaussianCurvature_eq (hF : ContDiffAt ℝ ∞ F (xy x))
    (hi : Function.Injective (fderiv ℝ F (xy x))) :
    IndependentTwo.gaussianCurvature (IndependentTwo.metric (F ∘ xy)) x =
      gaussianCurvature (induced F) (xy x) := by
  rw [IndependentTwo.gaussianCurvature, curvatureNumerator_eq hF hi, metric_eq, gram_det]
  rfl

theorem gaussEquation_iff (hF : ContDiffAt ℝ ∞ F (xy x))
    (hi : Function.Injective (fderiv ℝ F (xy x))) :
    (IndependentTwo.gaussianCurvature (IndependentTwo.metric (F ∘ xy)) x *
        (IndependentTwo.metric (F ∘ xy) x).det =
      ⟪IndependentTwo.alpha (F ∘ xy) x 0 0, IndependentTwo.alpha (F ∘ xy) x 1 1⟫ -
        ‖IndependentTwo.alpha (F ∘ xy) x 0 1‖ ^ 2) ↔
    (gaussianCurvature (induced F) (xy x) * (gram F (xy x)).det =
      ⟪secondForm F (xy x) 0 0, secondForm F (xy x) 1 1⟫ - ‖secondForm F (xy x) 0 1‖^2) := by
  rw [gaussianCurvature_eq hF hi, metric_eq, alpha_eq hi, alpha_eq hi, alpha_eq hi]

end HyperbolicPlane.Preliminaries.TwoComparison
