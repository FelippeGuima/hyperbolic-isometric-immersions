import Manuscript.Torus.Data

/-! # One-dimensional Fourier averages and reconstruction -/

noncomputable section
open Real MeasureTheory Set
namespace Manuscript.Torus

variable {T : ℝ} {g h : ℝ → ℂ}

theorem single_eq_on (hT : 0 < T) (g : ℝ → ℂ) (i : ℤ) :
    single T g i = fourierCoeffOn hT g i := by
  rw [fourierCoeffOn_eq_integral]
  generalize h : T - 0 = P
  rw [sub_zero] at h
  subst P
  rfl

theorem single_bound (hT : 0 < T) {M : ℝ} (h : ∀ t, ‖g t‖ ≤ M) (i : ℤ) :
    ‖single T g i‖ ≤ M := by
  rw [single, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
  have h' (x : ℝ) : ‖fourier (-i) (x : AddCircle T) * g x‖ ≤ M := by
    rw [norm_mul, show ‖fourier (-i) (x : AddCircle T)‖ = 1 from Circle.norm_coe _, one_mul]
    exact h x
  refine (mul_le_mul_of_nonneg_left (intervalIntegral.norm_integral_le_of_norm_le_const
    (fun x _ => h' x)) (by positivity : (0:ℝ) ≤ 1/T)).trans_eq ?_
  rw [sub_zero,abs_of_pos hT]
  field_simp

theorem continuous_wavelet (T : ℝ) (i : ℤ) :
    Continuous (fun x : ℝ => fourier i (x : AddCircle T)) :=
  (fourier i).continuous.comp (AddCircle.continuous_mk' T)

theorem single_linear (T : ℝ) (hg : Continuous g) (hh : Continuous h) (r : ℝ) (i : ℤ) :
    single T (fun x => r • g x + h x) i = r • single T g i + single T h i := by
  have hg' := (continuous_wavelet T (-i)).mul hg
  have hh' := (continuous_wavelet T (-i)).mul hh
  simp only [single, mul_add, mul_smul_comm]
  rw [intervalIntegral.integral_add ((continuous_const.smul hg').intervalIntegrable _ _)
    (hh'.intervalIntegrable _ _), intervalIntegral.integral_smul, smul_add, smul_comm _ r]

theorem single_continuous (T : ℝ) (i : ℤ) {g : ℝ → ℝ → ℂ}
    (hg : Continuous (Function.uncurry g)) :
    Continuous (fun x => single T (g x) i) := by
  apply continuous_const.smul
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun x t => fourier (-i) (t : AddCircle T) * g x t)
    (((continuous_wavelet T (-i)).comp continuous_snd).mul hg) _ _

theorem single_reconstruct (hT : 0 < T) (hg : Continuous g) (hp : Function.Periodic g T)
    (hs : Summable (single T g)) (x : ℝ) :
    HasSum (fun i => single T g i * fourier i (x : AddCircle T)) (g x) := by
  letI : Fact (0 < T) := ⟨hT⟩
  let G : C(AddCircle T, ℂ) := ⟨hp.lift,
    (QuotientAddGroup.isQuotientMap_mk (AddSubgroup.zmultiples T)).continuous_iff.mpr hg⟩
  have hcoe (t : ℝ) : G (t : AddCircle T) = g t := hp.lift_coe t
  have he : single T g = fourierCoeff G := by
    funext i
    rw [fourierCoeff_eq_intervalIntegral G i 0]
    simp only [single, zero_add, hcoe, smul_eq_mul]
  rw [he] at hs ⊢
  rw [← hcoe x]
  exact has_pointwise_sum_fourier_series_of_summable (f := G) hs _

theorem coeff_linear {L : ℝ} {f g : ℝ × ℝ → ℝ} (_hL : 0 < L)
    (hf : Smooth L f) (hg : Smooth L g) (r : ℝ) (j : ℤ × ℤ) :
    coeff L (r • f + g) j = r • coeff L f j + coeff L g j := by
  let F (u : ℝ × ℝ → ℝ) (θ : ℝ) (t : ℝ) : ℂ := u (t,θ)
  have hc (u : ℝ × ℝ → ℝ) (hu : Smooth L u) : Continuous (Function.uncurry (F u)) :=
    Complex.continuous_ofReal.comp (hu.1.continuous.comp continuous_swap)
  have he (θ : ℝ) : single L (fun t => ((r • f + g) (t,θ) : ℂ)) j.1 =
      r • single L (F f θ) j.1 + single L (F g θ) j.1 := by
    have h := single_linear L ((hc f hf).uncurry_left θ) ((hc g hg).uncurry_left θ) r j.1
    simpa [F, Complex.real_smul] using h
  unfold coeff
  simp_rw [he]
  exact single_linear _ (single_continuous L j.1 (hc f hf))
    (single_continuous L j.1 (hc g hg)) r j.2

end Manuscript.Torus
