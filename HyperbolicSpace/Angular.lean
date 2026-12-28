import HyperbolicSpace.Definitions
import Mathlib

/- The shared definitions for this module are in HyperbolicSpace.Definitions. -/

/-!
# The angular inverse on a reflected annulus

Section 8 uses the primitive based at the fixed meridian θ = 0. Reflection
symmetry makes the integral over a full turn vanish. Thus one can invert
the scalar equation on each circle without integrating in the radial
variable. All maps are lifted to the full coordinate plane.
-/

noncomputable section
open scoped ContDiff Interval
open MeasureTheory Set Filter Metric

namespace HyperbolicSpace.Annulus

/-! Differentiating a parameter integral on a fixed compact interval.
Adapted from the parameter integral argument of HyperbolicPlane/AngleParam.lean. -/
section ParameterIntegration

variable {P E : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

private def partialParam (f : P × ℝ → E) (x : P × ℝ) : P →L[ℝ] E :=
  (fderiv ℝ f x).comp (ContinuousLinearMap.inl ℝ P ℝ)

omit [FiniteDimensional ℝ P] [CompleteSpace E] in
private theorem partialParam_smooth {f : P × ℝ → E} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (partialParam f) :=
  (hf.fderiv_right (by simp)).clm_comp contDiff_const

omit [CompleteSpace E] in
private theorem integral_param_hasFDeriv {f : P × ℝ → E} (hf : ContDiff ℝ ∞ f)
    (p : P) (a b : ℝ) :
    HasFDerivAt (fun q => ∫ u in a..b, f (q, u))
      (∫ u in a..b, partialParam f (p,u)) p := by
  have hg := (partialParam_smooth hf).continuous
  obtain ⟨C,hC⟩ := ((isCompact_closedBall p 1).prod (isCompact_uIcc (a := a) (b := b))
    ).exists_bound_of_continuousOn hg.continuousOn
  apply intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := fun q u => f (q,u)) (F' := fun q u => partialParam f (q,u))
    (μ := volume) (a := a) (b := b) (x₀ := p) (ε := 1) (bound := fun _ => C) (by norm_num)
  · exact .of_forall fun q => (hf.continuous.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · exact (hf.continuous.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
  · exact (hg.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · exact ae_of_all _ fun u hu q hq => hC (q,u) ⟨ball_subset_closedBall hq, uIoc_subset_uIcc hu⟩
  · exact intervalIntegrable_const
  · exact ae_of_all _ fun u _ q _ => (hf.differentiable (by simp) (q,u)).hasFDerivAt.comp q
      (hasFDerivAt_prodMk_left q u)

private theorem integral_param_contDiff_nat (n : ℕ) {f : P × ℝ → E} (hf : ContDiff ℝ ∞ f)
    (a b : ℝ) : ContDiff ℝ n (fun q => ∫ u in a..b, f (q, u)) := by
  induction n generalizing E with
  | zero =>
    exact contDiff_zero.mpr (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun q u => f (q,u)) hf.continuous a b)
  | succ n ih =>
    rw [Nat.cast_succ, contDiff_succ_iff_fderiv]
    refine ⟨fun x => (integral_param_hasFDeriv hf x a b).differentiableAt, by simp, ?_⟩
    have he : fderiv ℝ (fun q => ∫ u in a..b, f (q,u)) =
        fun q => ∫ u in a..b, partialParam f (q,u) :=
      funext fun q => (integral_param_hasFDeriv hf q a b).fderiv
    rw [he]
    exact ih (partialParam_smooth hf)

end ParameterIntegration

variable {f q : Plane → ℝ}

@[simp] theorem angularPrimitive_zero (f : Plane → ℝ) (u : ℝ) :
    angularPrimitive f (u,0) = 0 := by simp [angularPrimitive]

@[simp] theorem angularSolve_zero (q f : Plane → ℝ) (u : ℝ) :
    angularSolve q f (u,0) = 0 := by simp [angularSolve]

/-- Rescaling the integration interval handles negative and zero angles as well. -/
theorem angularPrimitive_smooth (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (angularPrimitive f) := by
  let g := fun (x : Plane × ℝ) => f (x.1.1,x.1.2*x.2)
  have hg : ContDiff ℝ ∞ g := hf.comp
    (by fun_prop : ContDiff ℝ ∞ (fun x : Plane × ℝ => (x.1.1,x.1.2*x.2)))
  have hi : ContDiff ℝ ∞ (fun p : Plane => ∫ u in (0:ℝ)..1, g (p,u)) :=
    contDiff_infty.mpr fun n => integral_param_contDiff_nat n hg 0 1
  have he (p : Plane) : angularPrimitive f p = p.2 • ∫ u in (0:ℝ)..1, g (p,u) := by
    simpa [angularPrimitive,g] using (intervalIntegral.smul_integral_comp_mul_left
      (fun u => f (p.1,u)) (a := 0) (b := 1) p.2).symm
  rw [funext he]
  exact contDiff_snd.smul hi

theorem angularSolve_smooth (hq : ContDiff ℝ ∞ q) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (angularSolve q f) := by
  have h := angularPrimitive_smooth hq
  exact h.neg.exp.mul (angularPrimitive_smooth (h.exp.mul hf))

/-- A radial derivative passes through the angular primitive. -/
theorem angularPrimitive_radial (hf : ContDiff ℝ ∞ f) (p : Plane) :
    fderiv ℝ (angularPrimitive f) p (1,0) =
      angularPrimitive (fun x => fderiv ℝ f x (1,0)) p := by
  have hs := ((angularPrimitive_smooth hf).differentiable (by simp) p).hasFDerivAt
    |>.comp_hasDerivAt p.1 ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2))
  have hi := (integral_param_hasFDeriv hf p.1 0 p.2).hasDerivAt
  have hc : Continuous (fun u => partialParam f (p.1,u)) :=
    (partialParam_smooth hf).continuous.comp (continuous_const.prodMk continuous_id)
  calc
    _ = (∫ u in (0:ℝ)..p.2, partialParam f (p.1,u)) 1 := hs.unique hi
    _ = _ := by
      rw [ContinuousLinearMap.intervalIntegral_apply (hc.intervalIntegrable ..)]
      rfl

theorem angularPrimitive_hasDerivAt (hf : Continuous f) (u θ : ℝ) :
    HasDerivAt (fun t => angularPrimitive f (u,t)) (f (u,θ)) θ := by
  have h : Continuous (fun t => f (u,t)) :=
    hf.comp (continuous_const.prodMk continuous_id)
  exact intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable ..)
    (h.stronglyMeasurableAtFilter _ _) h.continuousAt

theorem angularPrimitive_angular (hf : ContDiff ℝ ∞ f) (p : Plane) :
    fderiv ℝ (angularPrimitive f) p (0,1) = f p := by
  have hs := ((angularPrimitive_smooth hf).differentiable (by simp) p).hasFDerivAt
    |>.comp_hasDerivAt p.2 ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2))
  exact hs.unique (angularPrimitive_hasDerivAt hf.continuous p.1 p.2)

/-- The integrating factor solves the scalar equation, including where q vanishes. -/
theorem angularSolve_eq (hq : ContDiff ℝ ∞ q) (hf : ContDiff ℝ ∞ f) (p : Plane) :
    fderiv ℝ (angularSolve q f) p (0,1) + q p * angularSolve q f p = f p := by
  have hs := ((angularSolve_smooth hq hf).differentiable (by simp) p).hasFDerivAt
    |>.comp_hasDerivAt p.2 ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2))
  have hi := ((angularPrimitive_hasDerivAt hq.continuous p.1 p.2).neg.exp).mul
    (angularPrimitive_hasDerivAt ((angularPrimitive_smooth hq).exp.continuous.mul hf.continuous)
      p.1 p.2)
  rw [hs.unique hi]
  simp only [angularSolve, Prod.mk.eta]
  have hcancel : Real.exp (-angularPrimitive q p) * Real.exp (angularPrimitive q p) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  linear_combination f p * hcancel

/-- Odd integrands have even primitives based at the origin. -/
theorem angularPrimitive_even (ho : ∀ u : ℝ, Function.Odd (fun θ => f (u,θ))) (u : ℝ) :
    Function.Even (fun θ => angularPrimitive f (u,θ)) := by
  intro θ
  have h := intervalIntegral.integral_comp_neg (fun t => f (u,t)) (a := 0) (b := θ)
  have hn (t : ℝ) : f (u,-t) = -f (u,t) := ho u t
  simp only [neg_zero, hn, intervalIntegral.integral_neg] at h
  simpa only [angularPrimitive, intervalIntegral.integral_symm (a := 0) (b := -θ),
    neg_inj] using h.symm

theorem angularPrimitive_fullTurn (ho : ∀ u : ℝ, Function.Odd (fun θ => f (u,θ)))
    (hp : ∀ u : ℝ, Function.Periodic (fun θ => f (u,θ)) (2*Real.pi)) (u : ℝ) :
    angularPrimitive f (u,2*Real.pi) = 0 := by
  have hn (t : ℝ) : f (u,2*Real.pi-t) = -f (u,t) := by
    rw [sub_eq_neg_add]
    exact (hp u (-t)).trans (ho u t)
  have h := intervalIntegral.integral_comp_sub_left (fun t => f (u,t)) (a := 0)
    (b := 2*Real.pi) (2*Real.pi)
  simp only [sub_self, sub_zero, hn, intervalIntegral.integral_neg] at h
  unfold angularPrimitive
  dsimp
  linarith

theorem angularPrimitive_periodic (hf : Continuous f)
    (ho : ∀ u : ℝ, Function.Odd (fun θ => f (u,θ)))
    (hp : ∀ u : ℝ, Function.Periodic (fun θ => f (u,θ)) (2*Real.pi)) (u : ℝ) :
    Function.Periodic (fun θ => angularPrimitive f (u,θ)) (2*Real.pi) := by
  intro θ
  have h : Continuous (fun t => f (u,t)) :=
    hf.comp (continuous_const.prodMk continuous_id)
  have hz : (∫ t in (0:ℝ)..2*Real.pi, f (u,t)) = 0 :=
    angularPrimitive_fullTurn ho hp u
  simpa [angularPrimitive, hz] using (hp u).intervalIntegral_add_eq_add 0 θ
    (fun a b => h.intervalIntegrable a b)

theorem angularSolve_even (hqo : ∀ u : ℝ, Function.Odd (fun θ => q (u,θ)))
    (hfo : ∀ u : ℝ, Function.Odd (fun θ => f (u,θ))) (u : ℝ) :
    Function.Even (fun θ => angularSolve q f (u,θ)) := by
  have he (v θ : ℝ) : angularPrimitive q (v,-θ) = angularPrimitive q (v,θ) :=
    angularPrimitive_even hqo v θ
  have h (v : ℝ) : Function.Odd (fun θ => Real.exp (angularPrimitive q (v,θ)) * f (v,θ)) := by
    intro θ
    dsimp
    rw [he, show f (v,-θ) = -f (v,θ) from hfo v θ, mul_neg]
  intro θ
  simp only [angularSolve, he]
  exact congrArg _ (angularPrimitive_even
    (f := fun p => Real.exp (angularPrimitive q p) * f p) h u θ)

theorem angularSolve_periodic (hq : ContDiff ℝ ∞ q) (hf : Continuous f)
    (hqo : ∀ u : ℝ, Function.Odd (fun θ => q (u,θ)))
    (hfo : ∀ u : ℝ, Function.Odd (fun θ => f (u,θ)))
    (hqp : ∀ u : ℝ, Function.Periodic (fun θ => q (u,θ)) (2*Real.pi))
    (hfp : ∀ u : ℝ, Function.Periodic (fun θ => f (u,θ)) (2*Real.pi)) (u : ℝ) :
    Function.Periodic (fun θ => angularSolve q f (u,θ)) (2*Real.pi) := by
  let g := fun p => Real.exp (angularPrimitive q p) * f p
  have hgp (v : ℝ) : Function.Periodic (fun θ => g (v,θ)) (2*Real.pi) :=
    ((angularPrimitive_periodic hq.continuous hqo hqp v).comp Real.exp).mul (hfp v)
  have hgo (v : ℝ) : Function.Odd (fun θ => g (v,θ)) := by
    intro θ
    change Real.exp (angularPrimitive q (v,-θ)) * f (v,-θ) = _
    rw [show angularPrimitive q (v,-θ) = angularPrimitive q (v,θ) from angularPrimitive_even hqo v θ,
      show f (v,-θ) = -f (v,θ) from hfo v θ, mul_neg]
  exact ((angularPrimitive_periodic hq.continuous hqo hqp u).comp
    (fun x => Real.exp (-x))).mul (angularPrimitive_periodic (f := g)
      ((angularPrimitive_smooth hq).exp.continuous.mul hf) hgo hgp u)

/-- The inverse does not enlarge support in the radial coordinate. -/
theorem angularSolve_eq_zero_of_slice (q : Plane → ℝ) {u : ℝ} (hf : ∀ t, f (u,t) = 0)
    (θ : ℝ) : angularSolve q f (u,θ) = 0 := by
  simp [angularSolve, angularPrimitive, hf]

/-- Reduction to the first turn gives a uniform bound on a complete parallel. -/
theorem norm_angularPrimitive_le {u C : ℝ}
    (hp : Function.Periodic (fun θ => angularPrimitive f (u,θ)) (2*Real.pi))
    (hb : ∀ θ : ℝ, ‖f (u,θ)‖ ≤ C) (θ : ℝ) :
    ‖angularPrimitive f (u,θ)‖ ≤ C * (2*Real.pi) := by
  obtain ⟨v,hv,he⟩ := hp.exists_mem_Ico₀ (by positivity) θ
  have hC := (norm_nonneg _).trans (hb 0)
  have hi := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := v)
    (f := fun t => f (u,t)) (C := C) (fun t _ => hb t)
  rw [sub_zero, abs_of_nonneg hv.1] at hi
  change angularPrimitive f (u,θ) = angularPrimitive f (u,v) at he
  rw [he]
  exact hi.trans (mul_le_mul_of_nonneg_left hv.2.le hC)

end HyperbolicSpace.Annulus
