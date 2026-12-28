import HyperbolicSpace.Definitions
import HyperbolicPlane.InitialJets

/- The shared definitions for this module are in HyperbolicSpace.Definitions. -/

/-! §6. The metric of the degree m Taylor surface and the original metric
have identical jets through order m − 1 at the center. -/

noncomputable section
open scoped ContDiff
namespace HyperbolicPlane.Gaussian
open JetAlgebra
open private complexMetricEntries_trace from HyperbolicPlane.NewtonInduction
open private real_trace_analytic from HyperbolicPlane.RealRestriction

theorem complexTaylorSurface_analytic (m : ℕ) (p : Plane) (F : Surface) (z : ℂ × ℂ) :
    AnalyticAt ℂ (complexTaylorSurface m p F) z :=
  AnalyticAt.pi fun _ => atComplexPoint_analytic _ _

theorem taylorSurface_trace (m : ℕ) (p : Plane) (F : Surface) (u : Plane) (i : Fin 4) :
    (taylorSurface m p F u i : ℂ) = complexTaylorSurface m p F (realPlaneInclusion u) i :=
  (atComplexPoint_real _ _).symm

theorem taylorSurface_smooth (m : ℕ) (p : Plane) (F : Surface) :
    ContDiff ℝ ∞ (taylorSurface m p F) :=
  (contDiff_piLp 2).mpr fun i => contDiff_iff_contDiffAt.mpr fun _ =>
    (real_trace_analytic (fun w => taylorSurface_trace m p F w i)
      (analyticAt_pi_iff.mp (complexTaylorSurface_analytic m p F _) i)).contDiffAt

theorem taylorSurface_mixed {F : Surface} (hF : ContDiff ℝ ∞ F) (m : ℕ) (p : Plane)
    (t x : ℕ) (h : t+x ≤ m) :
    mixedD t x (taylorSurface m p F) p = mixedD t x F p := by
  ext i
  rw [← real_projection_mixed (taylorSurface_smooth m p F), ← real_projection_mixed hF]
  apply Complex.ofReal_injective
  rw [mixedD_real_trace t x (fun w => analyticAt_pi_iff.mp (complexTaylorSurface_analytic m p F
      (realPlaneInclusion w)) i) (fun w => taylorSurface_trace m p F w i)]
  exact taylorPoly_complex_center m p _ t x h

private def metricPolynomial (k : Fin 3) : JetAlgebra.Polynomial 1 :=
  let a := coordinate 1 1 0 (by decide) (by decide)
  let b := coordinate 1 0 1 (by decide) (by decide)
  ![∑ i, a i*a i, ∑ i, a i*b i, ∑ i, b i*b i] k

private theorem metricPolynomial_eq (k : Fin 3) (F : Surface) :
    value (metricPolynomial k) F = fun u => metricEntries F u k := by
  funext u
  fin_cases k <;> simp [value,metricPolynomial,coordinate,jet,metricEntries,mixedD,
    EuclideanSpace.inner_eq_star_dotProduct,dotProduct,Fin.sum_univ_four]
  all_goals ring

private theorem iteratePolynomial (i : Fin 2) (n : ℕ) {j : ℕ} (P : JetAlgebra.Polynomial j) :
    ∃ Q : JetAlgebra.Polynomial (j+n), ∀ F : Surface, ContDiff ℝ ∞ F →
      (partialD i)^[n] (value P F) = value Q F := by
  induction n with
  | zero => exact ⟨P,fun _ _ => rfl⟩
  | succ n ih =>
    obtain ⟨Q,hQ⟩ := ih
    refine ⟨JetAlgebra.horizontal i Q,fun F hF => ?_⟩
    rw [Function.iterate_succ_apply',hQ _ hF]
    exact funext fun _ => partial_value _ _ hF.contDiffAt

theorem metricComponent_smooth {F : Surface} (hF : ContDiff ℝ ∞ F) (k : Fin 3) :
    ContDiff ℝ ∞ (fun u => metricEntries F u k) := by
  rw [← metricPolynomial_eq]
  exact contDiff_iff_contDiffAt.mpr fun _ => smooth_value _ hF.contDiffAt

/-- Every order r metric jet is a polynomial in positive jets of the surface
through order r + 1. In particular the value of the surface is irrelevant. -/
theorem metric_mixed_congr {F P : Surface} (hF : ContDiff ℝ ∞ F) (hP : ContDiff ℝ ∞ P)
    (p : Plane) (t x : ℕ) (k : Fin 3)
    (h : ∀ a b, 0 < a+b → a+b ≤ t+x+1 → mixedD a b P p = mixedD a b F p) :
    mixedD t x (fun u => metricEntries P u k) p = mixedD t x (fun u => metricEntries F u k) p := by
  obtain ⟨Q,hQ⟩ := iteratePolynomial 1 x (metricPolynomial k)
  obtain ⟨R,hR⟩ := iteratePolynomial 0 t Q
  have hj : jet (1+x+t) P p = jet (1+x+t) F p := by
    funext v
    exact congrArg (fun y : Ambient => y v.2)
      (h _ _ v.1.property (v.1.val.property.trans (by omega)))
  rw [← metricPolynomial_eq, ← metricPolynomial_eq, mixedD, mixedD, hQ _ hP, hQ _ hF,
    hR _ hP, hR _ hF, value, value, hj]

theorem taylor_metric_mixed {F : Surface} (hF : ContDiff ℝ ∞ F) (m : ℕ) (p : Plane)
    (t x : ℕ) (h : t+x < m) (k : Fin 3) :
    mixedD t x (fun u => metricEntries (taylorSurface m p F) u k) p =
      mixedD t x (fun u => metricEntries F u k) p :=
  metric_mixed_congr hF (taylorSurface_smooth m p F) p t x k fun a b _ hab =>
    taylorSurface_mixed hF m p a b (by omega)

theorem real_mixed_sub {f g : Plane → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (t x : ℕ) (p : Plane) : mixedD t x (fun u => f u - g u) p =
      mixedD t x f p - mixedD t x g p := by
  have hh := Profiles.mixedD_add (f := f-g) (hf.sub hg) hg t x
  rw [show (f-g)+g = f by abel] at hh
  change mixedD t x (f-g) p = _
  rw [hh, Pi.add_apply]; ring

/-- Equality of the two actual Taylor polynomials, before taking any estimates. -/
theorem taylor_metric_eq {F : Surface} (hF : ContDiff ℝ ∞ F) {g : Plane → ℝ}
    (hg : ContDiff ℝ ∞ g) (m : ℕ) (hm : 1 ≤ m) (p : Plane) (k : Fin 3) :
    taylorPoly (m-1) p (taylorCoefficients (m-1)
      (fun u => g u - metricEntries (taylorSurface m p F) u k) p) =
    taylorPoly (m-1) p (taylorCoefficients (m-1)
      (fun u => g u - metricEntries F u k) p) := by
  apply congrArg (taylorPoly (m-1) p)
  funext a
  have h := a.property
  unfold taylorCoefficients
  rw [real_mixed_sub hg (metricComponent_smooth (taylorSurface_smooth m p F) k),
    real_mixed_sub hg (metricComponent_smooth hF k),taylor_metric_mixed hF m p _ _ (by omega)]

theorem complexTaylor_metric_trace (m : ℕ) (p : Plane) (F : Surface) (u : Plane) (k : Fin 3) :
    (metricEntries (taylorSurface m p F) u k : ℂ) =
      complexMetricEntries (complexTaylorSurface m p F) (realPlaneInclusion u) k :=
  complexMetricEntries_trace (taylorSurface_smooth m p F)
    (fun _ => complexTaylorSurface_analytic m p F _) (taylorSurface_trace m p F) u k

end HyperbolicPlane.Gaussian
