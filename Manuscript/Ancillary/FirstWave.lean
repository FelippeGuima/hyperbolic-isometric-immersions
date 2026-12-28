import HyperbolicSpace.Definitions
import Manuscript.ProjectionEstimate
import Manuscript.Ancillary.ShortVariation

/- The shared definitions for this module are in HyperbolicSpace.Definitions. -/

/-! §3.  The first wave on any closed strip.  All estimates here use only
the defining properties of the leading profile, including its zero mean. -/

noncomputable section
open Set
open scoped ContDiff RealInnerProductSpace

namespace IndependentApproximation

variable {c Ω : ℝ} {χ lam : ℝ → ℝ} {L N : ℕ} {P : Expansion} {b : Strip} {t : ℝ}

theorem norm_V (c Ω : ℝ) (χ lam : ℝ → ℝ) (b : Strip) (t θ : ℝ) :
    ‖V c Ω χ lam b t θ‖ = Real.sqrt (a t ^ 2 - c ^ 2) := by
  have h (φ : ℝ) : ‖Real.cos φ • basis 2 + Real.sin φ • basis 3‖ = 1 := by
    simp [EuclideanSpace.norm_eq, basis, Fin.sum_univ_four, EuclideanSpace.single_apply,
      Real.cos_sq_add_sin_sq]
  simp only [V, norm_smul, h, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), mul_one]

theorem speed_ruling (hc : 0 < c) (hc1 : c < 1) (Ω : ℝ) (χ lam : ℝ → ℝ)
    (b : Strip) (t θ : ℝ) : ‖rulingVelocity c Ω χ lam b t θ‖ = a t := by
  have hv : ⟪basis 0, V c Ω χ lam b t θ⟫ = 0 := by
    simp [V, basis, PiLp.inner_apply, EuclideanSpace.single_apply]
  apply (sq_eq_sq₀ (norm_nonneg _) (a_pos t).le).mp
  rw [rulingVelocity, norm_add_sq_real, real_inner_smul_left, hv, norm_smul, norm_V,
    Real.sq_sqrt (seed_defect_pos hc hc1 t).le]
  simp [basis, EuclideanSpace.norm_single]

theorem positive_k (hN : 1 ≤ N) (b : Strip) : 0 < k N b := by
  have hn : 0 < N := hN
  cases b <;> unfold k d <;> positivity

theorem periodic_primitive_unique {f g : ℝ → Space}
    (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (hd : ∀ x, deriv f x = deriv g x)
    (hf₀ : (∫ x in (0 : ℝ)..(2 * Real.pi), f x) = 0)
    (hg₀ : (∫ x in (0 : ℝ)..(2 * Real.pi), g x) = 0) : f = g := by
  have hzero (x : ℝ) : deriv (f - g) x = 0 := by rw [deriv_sub (hf x) (hg x), hd, sub_self]
  funext x
  have hc : (fun y => f y - g y) = fun _ => f x - g x :=
    funext fun y => is_const_of_deriv_eq_zero (hf.sub hg) hzero y x
  have h := intervalIntegral.integral_sub
    (hf.continuous.intervalIntegrable (0 : ℝ) (2 * Real.pi) (μ := MeasureTheory.volume))
    (hg.continuous.intervalIntegrable _ _)
  rw [hc, intervalIntegral.integral_const, sub_zero, hf₀, hg₀, sub_zero] at h
  exact sub_eq_zero.mp ((smul_eq_zero.mp h).resolve_left (by positivity))

theorem first_angular (hL : 2 ≤ L) (ha : ansatz c Ω χ lam L N P)
    (ht : onStrip b t) (θ : ℝ) :
    HasDerivAt (fun y => P.U b 1 (t,y)) (V c Ω χ lam b t θ) θ := by
  obtain ⟨_, _, hu, hv⟩ := ha.2.2.2 b t ht
  obtain ⟨_, _, hd, _, _⟩ := hu 1 (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)
  rw [← hv θ]
  exact (((hd θ).differentiableAt (by simp)).comp θ
    ((differentiableAt_const t).prodMk differentiableAt_id)).hasDerivAt

private theorem continuous_V (c Ω : ℝ) (χ lam : ℝ → ℝ) (b : Strip) (t : ℝ) :
    Continuous (V c Ω χ lam b t) := by
    have hψ : Continuous (ψ lam (s χ b t)) := by
      unfold ψ
      exact continuous_const.mul (Real.continuous_arctan.comp (by fun_prop))
    unfold V
    fun_prop

theorem mean_V (hL : 2 ≤ L) (ha : ansatz c Ω χ lam L N P)
    (ht : onStrip b t) : (∫ θ in (0 : ℝ)..(2 * Real.pi), V c Ω χ lam b t θ) = 0 := by
  obtain ⟨_, _, hu, _⟩ := ha.2.2.2 b t ht
  obtain ⟨_, _, _, hp, _⟩ := hu 1 (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)
  have hc := continuous_V c Ω χ lam b t
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => first_angular hL ha ht y)
    (hc.intervalIntegrable ..)]
  exact sub_eq_zero.mpr (by simpa using hp 0)

theorem scaled_wave_deriv {U : ℝ → Space} {K x : ℝ} {u : Space}
    (hK : 0 < K) (hU : HasDerivAt U u (K*x)) :
    HasDerivAt (fun y => K⁻¹ • U (K*y)) u x := by
  have h := (hU.scomp x ((hasDerivAt_id' x).const_mul K)).fun_const_smul K⁻¹
  rw [mul_one, smul_smul, inv_mul_cancel₀ hK.ne', one_smul] at h
  exact h

theorem firstWave_dx (hL : 2 ≤ L) (hN : 1 ≤ N) (ha : ansatz c Ω χ lam L N P)
    (ht : onStrip b t) (x : ℝ) :
    HasDerivAt (fun y => firstWave c N P b (t,y))
      (rulingVelocity c Ω χ lam b t (k N b * x)) x := by
  have h := (((hasDerivAt_id' x).const_mul c).smul_const (basis 0)).const_add (Γ c t)
  rw [mul_one] at h
  exact h.fun_add (scaled_wave_deriv (positive_k hN b) (first_angular hL ha ht _))

theorem firstWave_length (hc : 0 < c) (hc1 : c < 1) (hL : 2 ≤ L) (hN : 1 ≤ N)
    (ha : ansatz c Ω χ lam L N P) (ht : onStrip b t) (x : ℝ) :
    (∫ y in x..(x + 2*Real.pi / k N b), ‖deriv (fun r => firstWave c N P b (t,r)) y‖) =
      2*Real.pi * a t / k N b := by
  simp_rw [fun y => (firstWave_dx hL hN ha ht y).deriv, speed_ruling hc hc1]
  rw [intervalIntegral.integral_const, smul_eq_mul]
  ring

theorem firstWave_chord (hc : 0 < c) (hL : 2 ≤ L) (hN : 1 ≤ N)
    (ha : ansatz c Ω χ lam L N P) (ht : onStrip b t) (x : ℝ) :
    ‖firstWave c N P b (t,x + 2*Real.pi / k N b) - firstWave c N P b (t,x)‖ =
      2*Real.pi * c / k N b := by
  obtain ⟨_, _, hu, _⟩ := ha.2.2.2 b t ht
  obtain ⟨_, _, _, hp, _⟩ := hu 1 (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)
  have hk := positive_k hN b
  have hper := hp (k N b * x)
  simp only [firstWave, seedMap, mul_add, mul_div_cancel₀ _ hk.ne', hper,
    add_sub_add_right_eq_sub, add_sub_add_left_eq_sub, add_smul, add_sub_cancel_left,
    norm_smul, basis, EuclideanSpace.norm_single, norm_one, Real.norm_eq_abs,
    abs_of_pos (show 0 < c * (2*Real.pi / k N b) by positivity)]
  ring

private theorem zeroMean_primitive_bound {f g : ℝ → Space} {C T : ℝ} (hC : 0 ≤ C) (hT : 0 < T)
    (hd : ∀ x, HasDerivAt f (g x) x) (hg : Continuous g) (hb : ∀ x, ‖g x‖ ≤ C)
    (hp : Function.Periodic f T) (hm : (∫ x in (0 : ℝ)..T, f x) = 0) (x : ℝ) :
    ‖f x‖ ≤ T * C := by
  have hdiff (y : ℝ) (hy : y ∈ uIoc x (x+T)) : ‖f x - f y‖ ≤ T*C := by
    rw [uIoc_of_le (le_add_of_nonneg_right hT.le)] at hy
    have ht := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hd r)
      (hg.intervalIntegrable x y)
    rw [norm_sub_rev, ← ht]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (fun r _ => hb r)).trans ?_
    rw [abs_of_nonneg (sub_nonneg.mpr hy.1.le), mul_comm C]
    exact mul_le_mul_of_nonneg_right (by linarith [hy.2]) hC
  have hf : Continuous f := continuous_iff_continuousAt.mpr fun y => (hd y).continuousAt
  have hr := intervalIntegral.norm_integral_le_of_norm_le_const hdiff
  rw [intervalIntegral.integral_sub (intervalIntegrable_const (by finiteness)) (hf.intervalIntegrable ..),
    intervalIntegral.integral_const, hp.intervalIntegral_add_eq x 0, zero_add, hm,
    sub_zero, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hT,
    mul_comm (T*C)] at hr
  exact (mul_le_mul_iff_right₀ hT).mp hr

theorem firstWave_displacement (hL : 2 ≤ L) (hN : 1 ≤ N) (ha : ansatz c Ω χ lam L N P)
    (ht : onStrip b t) (x : ℝ) :
    ‖firstWave c N P b (t,x) - seedMap c (t,x)‖ ≤ 2 * Real.pi * a t / k N b := by
  obtain ⟨_, _, hu, _⟩ := ha.2.2.2 b t ht
  obtain ⟨_, _, _, hp, hm⟩ := hu 1 (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)
  have hv (y : ℝ) : ‖V c Ω χ lam b t y‖ ≤ a t := by
    rw [norm_V, Real.sqrt_le_iff]
    exact ⟨(a_pos t).le, sub_le_self _ (sq_nonneg _)⟩
  have hb := zeroMean_primitive_bound (a_pos t).le (by positivity)
    (first_angular hL ha ht) (continuous_V ..) hv hp hm (k N b * x)
  have hk := positive_k hN b
  rw [firstWave, add_sub_cancel_left, norm_smul, z, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hk), inv_mul_eq_div]
  exact div_le_div_of_nonneg_right hb hk.le

end IndependentApproximation
