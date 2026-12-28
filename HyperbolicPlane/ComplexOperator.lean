import HyperbolicSpace.Definitions
import HyperbolicPlane.ComplexContinuation
import HyperbolicPlane.RealRestriction
import HyperbolicPlane.JetStability
import HyperbolicPlane.SeparatedJets
import HyperbolicPlane.Newton

/- The shared definitions for this module are in HyperbolicSpace.Definitions. -/

/-! Complex evaluation of the rational differential right inverse in §6. A
holomorphic identity on a variable-width tube is determined by its real trace. -/
noncomputable section
open Complex Set
open scoped ContDiff BigOperators
namespace HyperbolicPlane
open JetStability
open private real_trace_analytic partial_real_trace from HyperbolicPlane.RealRestriction

private theorem ceval_analytic {σ : Type} {f : ℂ × ℂ → σ → ℂ} {z : ℂ × ℂ}
    (h : ∀ i, AnalyticAt ℂ (fun u => f u i) z) (P : MvPolynomial σ ℝ) :
    AnalyticAt ℂ (fun u => ceval P (f u)) z :=
  AnalyticAt.aeval_mvPolynomial h P

theorem RationalOperator.complexRun_analytic {q j : ℕ} (R : RationalOperator q j)
    {f : ℂ × ℂ → Fin 4 → ℂ} {h : ℂ × ℂ → SymEntries ℂ} {z : ℂ × ℂ}
    (hf : AnalyticAt ℂ f z) (hh : AnalyticAt ℂ h z)
    (hn : ∀ a k i, ceval (R.den a k i) (complexJet j f z) ≠ 0) :
    AnalyticAt ℂ (R.complexRun f h) z := by
  have hj (v : JetVar j) : AnalyticAt ℂ (fun p => complexJet j f p v) z :=
    mixedD_analyticAt (analyticAt_pi_iff.mp hf v.2) _ _
  apply AnalyticAt.pi
  intro i
  apply Finset.univ.analyticAt_fun_sum
  intro a _
  apply Finset.univ.analyticAt_fun_sum
  intro k _
  exact ((ceval_analytic hj _).fun_div (ceval_analytic hj _) (hn a k i)).mul
    (mixedD_analyticAt (analyticAt_pi_iff.mp hh k) _ _)

theorem complexJet_real_trace {F : Surface} {f : ℂ × ℂ → Fin 4 → ℂ} (hF : ContDiff ℝ ∞ F)
    (hf : ∀ p, AnalyticAt ℂ f (realPlaneInclusion p)) (he : ∀ p i, (F p i : ℂ) = f (realPlaneInclusion p) i)
    (j : ℕ) (p : Plane) : complexJet j f (realPlaneInclusion p) = fun v => (jet j F p v : ℂ) := by
  funext v
  let i := v.2
  let t := v.1.val.val.1.val
  let x := v.1.val.val.2.val
  let L : Ambient →L[ℝ] ℝ := PiLp.proj 2 _ i
  have hr := mixedD_real_trace t x (fun u => analyticAt_pi_iff.mp (hf u) i) (fun u => he u i) p
  have hL := congrFun (Profiles.mixedD_clm L hF t x) p
  change mixedD t x (fun u => f u i) (realPlaneInclusion p) = ((mixedD t x F p i : ℝ) : ℂ)
  exact hr.symm.trans (congrArg Complex.ofReal hL)

theorem RationalOperator.complexRun_real_trace {q j : ℕ} (R : RationalOperator q j)
    {F : Surface} {H : Tensor} {f : ℂ × ℂ → Fin 4 → ℂ} {h : ℂ × ℂ → SymEntries ℂ}
    (hF : ContDiff ℝ ∞ F) (hf : ∀ p, AnalyticAt ℂ f (realPlaneInclusion p))
    (hh : ∀ p, AnalyticAt ℂ h (realPlaneInclusion p)) (ef : ∀ p i, (F p i : ℂ) = f (realPlaneInclusion p) i)
    (eh : ∀ p k, (H p k : ℂ) = h (realPlaneInclusion p) k) (p : Plane) (i : Fin 4) :
    (R.run F H p i : ℂ) = R.complexRun f h (realPlaneInclusion p) i := by
  unfold RationalOperator.run RationalOperator.complexRun
  rw [complexJet_real_trace hF hf ef]
  simp only [PiLp.toLp_apply, Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_div, ceval_real]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro k _
  exact congrArg (_ * ·) (mixedD_real_trace _ _ (fun u => analyticAt_pi_iff.mp (hh u) k) (fun u => eh u k) p)

private theorem partial_coordinate_trace {F : Surface} {f : ℂ × ℂ → Fin 4 → ℂ}
    (hF : ContDiff ℝ ∞ F) (hf : ∀ p, AnalyticAt ℂ f (realPlaneInclusion p))
    (he : ∀ p i, (F p i : ℂ) = f (realPlaneInclusion p) i) (p : Plane) (a : Fin 2) (i : Fin 4) :
    ((partialD a F p i : ℝ) : ℂ) = partialD a f (realPlaneInclusion p) i := by
  let L : Ambient →L[ℝ] ℝ := PiLp.proj 2 _ i
  let M : (Fin 4 → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj i
  have r := (L.hasFDerivAt.comp p (hF.differentiable (by simp) p).hasFDerivAt).fderiv
  have c := (M.hasFDerivAt.comp _ (hf p).differentiableAt.hasFDerivAt).fderiv
  have H := partial_real_trace (fun u => he u i) (analyticAt_pi_iff.mp (hf p) i) a
  unfold partialD at *
  rw [show (fun u => F u i) = L ∘ F from rfl, r,show (fun u => f u i) = M ∘ f from rfl, c] at H
  exact H

def metricSlot (i k : Fin 2) : Fin 3 := ⟨i.val+k.val,by omega⟩

private theorem variation_trace {F V : Surface} {f v : ℂ × ℂ → Fin 4 → ℂ}
    (hF : ContDiff ℝ ∞ F) (hV : ContDiff ℝ ∞ V) (hf : ∀ p, AnalyticAt ℂ f (realPlaneInclusion p))
    (hv : ∀ p, AnalyticAt ℂ v (realPlaneInclusion p))
    (ef : ∀ p i, (F p i : ℂ) = f (realPlaneInclusion p) i)
    (ev : ∀ p i, (V p i : ℂ) = v (realPlaneInclusion p) i) (p : Plane) (i k : Fin 2) :
    (metricVariation F V p (metricSlot i k) : ℂ) = complexVariationEntry f v (realPlaneInclusion p) i k := by
  have h₁ := partial_coordinate_trace hF hf ef p
  have h₂ := partial_coordinate_trace hV hv ev p
  unfold complexVariationEntry
  simp_rw [← h₁,← h₂]
  fin_cases i <;> fin_cases k <;> simp [metricVariation,metricSlot,EuclideanSpace.inner_eq_star_dotProduct,
    dotProduct, Fin.sum_univ_four] <;> ring

/-- On jets of holomorphic maps real along the real plane, the very same rational
operator solves the complex first variation everywhere on the variable-width tube. -/
theorem RationalOperator.rightInverse_on_tube {q j : ℕ} (R : RationalOperator q j) (hR : R.RightInverse)
    (w : ℝ → ℝ) (hw : Continuous w) (hp : ∀ x, 0 < w x)
    {F : Surface} {H : Tensor} {f : ℂ × ℂ → Fin 4 → ℂ} {h : ℂ × ℂ → SymEntries ℂ}
    (hF : ContDiff ℝ ∞ F) (hH : ContDiff ℝ ∞ H)
    (hf : AnalyticOnNhd ℂ f {z | |z.1.im| < w z.1.re ∧ |z.2.im| < w z.1.re})
    (hh : AnalyticOnNhd ℂ h {z | |z.1.im| < w z.1.re ∧ |z.2.im| < w z.1.re})
    (ef : ∀ p i, (F p i : ℂ) = f (realPlaneInclusion p) i)
    (eh : ∀ p k, (H p k : ℂ) = h (realPlaneInclusion p) k)
    (hn : ∀ z : ℂ × ℂ, |z.1.im| < w z.1.re ∧ |z.2.im| < w z.1.re →
      ∀ a k i, ceval (R.den a k i) (complexJet j f z) ≠ 0)
    (z : ℂ × ℂ) (hz : |z.1.im| < w z.1.re ∧ |z.2.im| < w z.1.re) (i k : Fin 2) :
    complexVariationEntry f (R.complexRun f h) z i k = h z (metricSlot i k) := by
  let D := {u : ℂ × ℂ | |u.1.im| < w u.1.re ∧ |u.2.im| < w u.1.re}
  let v := R.complexRun f h
  let V := R.run F H
  have mem (p : Plane) : realPlaneInclusion p ∈ D := by
    change |(p.1 : ℂ).im| < w (p.1 : ℂ).re ∧ |(p.2 : ℂ).im| < w (p.1 : ℂ).re
    simp [hp]
  have hv (u : ℂ × ℂ) (hu : u ∈ D) : AnalyticAt ℂ v u :=
    R.complexRun_analytic (hf u hu) (hh u hu) (hn u hu)
  have ev (p : Plane) (a : Fin 4) : (V p a : ℂ) = v (realPlaneInclusion p) a :=
    R.complexRun_real_trace hF (fun u => hf _ (mem u)) (fun u => hh _ (mem u)) ef eh p a
  have hV : ContDiff ℝ ∞ V := (contDiff_piLp 2).mpr fun a => contDiff_iff_contDiffAt.mpr fun p =>
    (real_trace_analytic (fun u => ev u a) (analyticAt_pi_iff.mp (hv _ (mem p)) a)).contDiffAt
  have real_eq (p : Plane) :
      complexVariationEntry f v (realPlaneInclusion p) i k = h (realPlaneInclusion p) (metricSlot i k) := by
    rw [← variation_trace hF hV (fun u => hf _ (mem u)) (fun u => hv _ (mem u)) ef ev,← eh]
    have nh (a : Multi q) (b : Fin 3) (c : Fin 4) := hn _ (mem p) a b c
    simp_rw [complexJet_real_trace hF (fun u => hf _ (mem u)) ef,ceval_real,Complex.ofReal_ne_zero] at nh
    exact congrArg (fun y : SymEntries ℝ => (y (metricSlot i k) : ℂ)) (hR F H p hF.contDiffAt hH.contDiffAt nh)
  apply continuation_on_variable_tube w hw hp _ (fun u hu => analyticAt_pi_iff.mp (hh u hu) _) (fun x y => real_eq (x,y)) hz
  intro u hu
  have pd (a : Fin 2) {y : ℂ × ℂ → Fin 4 → ℂ} (H : AnalyticAt ℂ y u) : AnalyticAt ℂ (partialD a y) u :=
    (H.fderiv.contDiffAt (n := ω) |>.clm_apply contDiffAt_const).analyticAt
  apply Finset.univ.analyticAt_fun_sum
  intro a _
  exact ((analyticAt_pi_iff.mp (pd i (hf u hu)) a).mul (analyticAt_pi_iff.mp (pd k (hv u hu)) a)).add
    ((analyticAt_pi_iff.mp (pd k (hf u hu)) a).mul (analyticAt_pi_iff.mp (pd i (hv u hu)) a))

end HyperbolicPlane
