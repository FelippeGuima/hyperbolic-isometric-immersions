import HyperbolicPlane.Profiles

/-! The normalized primitive on the angular circle, including the factor at frequency joins. -/
noncomputable section
open scoped Interval
open MeasureTheory
namespace HyperbolicPlane.Profiles
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

theorem mean_const (v : E) : mean (fun _ => v) = v := by
  simp only [mean, intervalIntegral.integral_const, sub_zero, smul_smul,
    inv_mul_cancel₀ (by positivity : 2 * Real.pi ≠ 0), one_smul]

omit [CompleteSpace E] in
theorem mean_sub {f g : ℝ → E} (hf : Continuous f) (hg : Continuous g) :
    mean (f-g) = mean f - mean g := by
  unfold mean
  simp only [Pi.sub_apply]
  rw [intervalIntegral.integral_sub (hf.intervalIntegrable ..) (hg.intervalIntegrable ..), smul_sub]

private def antideriv (f : ℝ → E) (x : ℝ) := ∫ u in (0:ℝ)..x, f u

private theorem antideriv_hasDerivAt {f : ℝ → E} (hf : Continuous f) (x : ℝ) :
    HasDerivAt (antideriv f) (f x) x :=
  intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable ..)
    (hf.stronglyMeasurableAtFilter _ _) hf.continuousAt

theorem primitive_hasDerivAt {f : ℝ → E} (hf : Continuous f) (x : ℝ) :
    HasDerivAt (primitive f) (f x) x :=
  (antideriv_hasDerivAt hf x).sub_const _

theorem mean_primitive {f : ℝ → E} (hf : Continuous f) : mean (primitive f) = 0 := by
  have hc : Continuous (antideriv f) := continuous_iff_continuousAt.mpr
    (fun t => (antideriv_hasDerivAt hf t).continuousAt)
  change mean (antideriv f - fun _ => mean (antideriv f)) = 0
  rw [mean_sub hc continuous_const, mean_const, sub_self]

omit [CompleteSpace E] in
private theorem antideriv_periodic {f : ℝ → E} (hf : Continuous f)
    (hp : Function.Periodic f (2 * Real.pi)) (h0 : mean f = 0) :
    Function.Periodic (antideriv f) (2 * Real.pi) := by
  have hi : (∫ u in (0:ℝ)..2*Real.pi, f u) = 0 := by
    exact (smul_eq_zero.mp h0).resolve_left (by positivity)
  intro x
  simpa [antideriv, hi] using hp.intervalIntegral_add_eq_add 0 x
    (fun a b => hf.intervalIntegrable a b)

omit [CompleteSpace E] in
theorem primitive_periodic {f : ℝ → E} (hf : Continuous f)
    (hp : Function.Periodic f (2 * Real.pi)) (h0 : mean f = 0) :
    Function.Periodic (primitive f) (2 * Real.pi) := fun x =>
  congrArg (· - mean (antideriv f)) (antideriv_periodic hf hp h0 x)

omit [CompleteSpace E] in
theorem mean_double {f : ℝ → E} (hf : Continuous f)
    (hp : Function.Periodic f (2 * Real.pi)) : mean (fun x => f (2*x)) = mean f := by
  have hi := hp.intervalIntegral_add_eq_add 0 (2*Real.pi) (fun a b => hf.intervalIntegrable a b)
  simp only [zero_add] at hi
  unfold mean
  rw [intervalIntegral.integral_comp_mul_left f (by norm_num : (2:ℝ) ≠ 0), mul_zero,
      two_mul (2*Real.pi), hi, ← two_smul ℝ, inv_smul_smul₀ (by norm_num : (2:ℝ) ≠ 0)]

/-- The primitive of the doubled profile acquires 1/2; subtracting the mean is essential. -/
theorem primitive_double {f : ℝ → E} (hf : Continuous f)
    (hp : Function.Periodic f (2 * Real.pi)) (h0 : mean f = 0) (θ : ℝ) :
    primitive (fun x => f (2*x)) θ = (2:ℝ)⁻¹ • primitive f (2*θ) := by
  have hc : Continuous (antideriv f) := continuous_iff_continuousAt.mpr
    (fun t => (antideriv_hasDerivAt hf t).continuousAt)
  have hd (x : ℝ) : antideriv (fun u => f (2*u)) x = (2:ℝ)⁻¹ • antideriv f (2*x) := by
    simp [antideriv, intervalIntegral.integral_comp_mul_left]
  change antideriv _ θ - mean (antideriv _) = _ • (antideriv f _ - mean (antideriv f))
  rw [hd, funext hd]
  have hs (g : ℝ → E) (k : ℝ) : mean (fun x => k • g x) = k • mean g := by
    unfold mean
    rw [intervalIntegral.integral_smul]
    exact smul_comm _ _ _
  rw [hs, mean_double hc (antideriv_periodic hf hp h0), smul_sub]

end HyperbolicPlane.Profiles
