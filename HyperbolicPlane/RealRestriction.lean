import HyperbolicSpace.Definitions
import HyperbolicPlane.Operators

/- The shared definitions for this module are in HyperbolicSpace.Definitions. -/

/-! The real traces of holomorphic scalar fields and their ordered derivatives in §6. -/
noncomputable section
open Complex
open scoped ContDiff
namespace HyperbolicPlane

private theorem real_trace_analytic {f : ℂ × ℂ → ℂ} {F : Plane → ℝ}
    (h : ∀ p, (F p : ℂ) = f (realPlaneInclusion p)) {p : Plane}
    (hf : AnalyticAt ℂ f (realPlaneInclusion p)) : AnalyticAt ℝ F p := by
  have he : F = reCLM ∘ f ∘ realPlaneInclusion := by
    funext q
    exact congrArg Complex.re (h q)
  rw [he]
  exact (reCLM.analyticAt _).comp ((hf.restrictScalars (𝕜 := ℝ)).comp (realPlaneInclusion.analyticAt _))

private theorem partial_analytic {f : ℂ × ℂ → ℂ} {z : ℂ × ℂ} (h : AnalyticAt ℂ f z) (i : Fin 2) :
    AnalyticAt ℂ (partialD i f) z := by
  exact (h.fderiv.contDiffAt (n := ω) |>.clm_apply contDiffAt_const).analyticAt

/-- Taking an ordered coordinate jet preserves complex analyticity. -/
theorem mixedD_analyticAt {f : ℂ × ℂ → ℂ} {z : ℂ × ℂ} (hf : AnalyticAt ℂ f z) (t x : ℕ) :
    AnalyticAt ℂ (mixedD t x f) z := by
  have hi (i : Fin 2) (n : ℕ) {a : ℂ × ℂ → ℂ} (ha : AnalyticAt ℂ a z) :
      AnalyticAt ℂ ((partialD i)^[n] a) z := by
    induction n with
    | zero => exact ha
    | succ n ih => rw [Function.iterate_succ_apply']; exact partial_analytic ih i
  exact hi 0 t (hi 1 x hf)

private theorem partial_real_trace {f : ℂ × ℂ → ℂ} {F : Plane → ℝ}
    (h : ∀ p, (F p : ℂ) = f (realPlaneInclusion p)) {p : Plane}
    (hf : AnalyticAt ℂ f (realPlaneInclusion p)) (i : Fin 2) :
    ((partialD i F p : ℝ) : ℂ) = partialD i f (realPlaneInclusion p) := by
  have A := ofRealCLM.hasFDerivAt.comp p (real_trace_analytic h hf).differentiableAt.hasFDerivAt
  have B := (hf.differentiableAt.hasFDerivAt.restrictScalars ℝ).comp p realPlaneInclusion.hasFDerivAt
  have he : ofRealCLM ∘ F = f ∘ realPlaneInclusion := funext h
  rw [he] at A
  have eq := congrArg (fun S : Plane →L[ℝ] ℂ => S (if i = 0 then (1,0) else (0,1))) (A.unique B)
  have hi : realPlaneInclusion (if i = 0 then (1,0) else (0,1)) =
      (if i = 0 then (1,0) else (0,1) : ℂ × ℂ) := by
    fin_cases i <;> simp [realPlaneInclusion, ContinuousLinearMap.prodMap]
  exact eq.trans (congrArg (fderiv ℂ f (realPlaneInclusion p)) hi)

private theorem iterate_real_trace (i : Fin 2) (n : ℕ) {f : ℂ × ℂ → ℂ} {F : Plane → ℝ}
    (hf : ∀ p, AnalyticAt ℂ f (realPlaneInclusion p)) (h : ∀ p, (F p : ℂ) = f (realPlaneInclusion p)) :
    (∀ p, AnalyticAt ℂ ((partialD i)^[n] f) (realPlaneInclusion p)) ∧
      ∀ p, ((((partialD i)^[n] F) p : ℝ) : ℂ) = ((partialD i)^[n] f) (realPlaneInclusion p) := by
  induction n with
  | zero => exact ⟨hf,h⟩
  | succ n ih =>
    simp only [Function.iterate_succ_apply']
    exact ⟨fun p => partial_analytic (ih.1 p) i, fun p => partial_real_trace ih.2 (ih.1 p) i⟩

/-- Every derivative entering a rational coefficient or a tensor input on the real
plane is the complex derivative of the extension evaluated at the same real point. -/
theorem mixedD_real_trace (t x : ℕ) {f : ℂ × ℂ → ℂ} {F : Plane → ℝ}
    (hf : ∀ p, AnalyticAt ℂ f (realPlaneInclusion p)) (h : ∀ p, (F p : ℂ) = f (realPlaneInclusion p)) (p : Plane) :
    ((mixedD t x F p : ℝ) : ℂ) = mixedD t x f (realPlaneInclusion p) := by
  obtain ⟨ha,he⟩ := iterate_real_trace 1 x hf h
  exact (iterate_real_trace 0 t ha he).2 p

end HyperbolicPlane
