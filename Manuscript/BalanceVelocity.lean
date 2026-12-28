import HyperbolicSpace.Definitions
import Manuscript.Balance

/- The shared definitions for this module are in HyperbolicSpace.Definitions. -/

/-! Constant extensions through the collars and the twisted angular velocity of §3. -/

noncomputable section
open Set Real Filter MeasureTheory
open scoped ContDiff Topology

namespace IndependentApproximation

variable {χ lam : ℝ → ℝ}

/-- A smooth cutoff with both quarter-interval collars. -/
theorem exists_cutoff : ∃ χ : ℝ → ℝ, cutoff χ := by
  refine ⟨fun u => Real.smoothTransition (2*u - 1/2), ?_, ?_, ?_, ?_⟩
  · exact (Real.smoothTransition.contDiff.comp
      (by fun_prop : ContDiff ℝ ∞ (fun u : ℝ => 2*u - 1/2))).contDiffOn
  · exact fun _ _ => ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  · exact fun _ hu => Real.smoothTransition.zero_of_nonpos (by linarith [hu.2])
  · exact fun _ hu => Real.smoothTransition.one_of_one_le (by linarith [hu.1])

theorem cutoff.extendCutoff_spec (h : cutoff χ) : cutoff (extendCutoff χ) :=
  ⟨h.extendCutoff_contDiff.contDiffOn, fun u _ => h.extendCutoff_mem u,
    fun _ hu => h.extendCutoff_left hu.2, fun _ hu => h.extendCutoff_right hu.1⟩

private theorem step_pos : 0 < h₀ := div_pos (Real.log_pos (by norm_num)) (by norm_num)

/-- The closed strip permits evaluation of the original cutoff even at both joins. -/
theorem onStrip.switch_mem {j : ℕ} {t : ℝ} (ht : onStrip (some j) t) :
    |t| / h₀ - j - 1 ∈ Icc (0 : ℝ) 1 := by
  change ((j : ℝ) + 1) * h₀ ≤ |t| ∧ |t| ≤ ((j : ℝ) + 2) * h₀ at ht
  constructor
  · linarith [(le_div_iff₀ step_pos).mpr ht.1]
  · linarith [(div_le_iff₀ step_pos).mpr ht.2]

theorem cutoff.s_mem (h : cutoff χ) {b : Strip} {t : ℝ} (ht : onStrip b t) :
    s χ b t ∈ Icc 0 1 := by
  cases b with
  | none => exact ⟨le_rfl, zero_le_one⟩
  | some j => exact h.2.1 ht.switch_mem

theorem s_extendCutoff_eq (χ : ℝ → ℝ) {b : Strip} {t : ℝ} (ht : onStrip b t) :
    s (extendCutoff χ) b t = s χ b t := by
  cases b with
  | none => rfl
  | some j => exact ((eqOn_extendCutoff χ) ht.switch_mem).symm

theorem cutoff.s_extendCutoff_mem (h : cutoff χ) (b : Strip) (t : ℝ) :
    s (extendCutoff χ) b t ∈ Icc 0 1 := by
  cases b with
  | none => exact ⟨le_rfl, zero_le_one⟩
  | some j => exact h.extendCutoff_mem _

/-- The absolute value in the two-ended index causes no singularity at t = 0,
where the argument lies strictly inside the constant left region. -/
theorem cutoff.s_extendCutoff_contDiff (h : cutoff χ) (b : Strip) :
    ContDiff ℝ ∞ (s (extendCutoff χ) b) := by
  cases b with
  | none => exact contDiff_const
  | some j =>
    rw [contDiff_iff_contDiffAt]
    intro t
    by_cases ht : t = 0
    · subst t
      have hc : Continuous (fun u : ℝ => |u| / h₀ - j - 1) := by fun_prop
      have hlt : |(0 : ℝ)| / h₀ - j - 1 < 1/4 := by
        rw [abs_zero, zero_div]
        linarith [Nat.cast_nonneg (α := ℝ) j]
      apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      filter_upwards [hc.continuousAt.eventually (gt_mem_nhds hlt)] with u hu
      exact h.extendCutoff_left (le_of_lt hu)
    · have hu : ContDiffAt ℝ ∞ (fun u : ℝ => |u| / h₀ - j - 1) t :=
        (((contDiffAt_id.abs ht).div_const _).sub contDiffAt_const).sub contDiffAt_const
      exact h.extendCutoff_contDiff.contDiffAt.comp t hu

theorem V_periodic (c Ω : ℝ) (χ lam : ℝ → ℝ) (b : Strip) (t : ℝ) :
    Function.Periodic (V c Ω χ lam b t) (2*π) := by
  intro θ
  simp only [V, ψ_periodic lam (s χ b t) θ]

theorem V_contDiff_angle (c Ω : ℝ) (χ lam : ℝ → ℝ) (b : Strip) (t : ℝ) :
    ContDiff ℝ ∞ (V c Ω χ lam b t) := by
  have hφ : ContDiff ℝ ∞ (fun θ => Ω * t + ψ lam (s χ b t) θ) :=
    contDiff_const.add (ψ_contDiff_angle lam (s χ b t))
  exact contDiff_const.smul ((hφ.cos.smul contDiff_const).add (hφ.sin.smul contDiff_const))

/-- Rotation by the twist angle preserves both scalar mean constraints. -/
theorem balanced.integral_rotated (h : balanced lam) {u : ℝ} (hu : u ∈ Icc 0 1) (α : ℝ) :
    (∫ θ in (0:ℝ)..2*π, cos (α + ψ lam u θ)) = 0 ∧
    (∫ θ in (0:ℝ)..2*π, sin (α + ψ lam u θ)) = 0 := by
  have hc := Real.continuous_cos.comp (ψ_contDiff_angle lam u).continuous
  have hs := Real.continuous_sin.comp (ψ_contDiff_angle lam u).continuous
  have hi (x : ℝ) : IntervalIntegrable (fun θ => x * cos (ψ lam u θ)) volume 0 (2*π) :=
    (continuous_const.mul hc).intervalIntegrable _ _
  have hj (x : ℝ) : IntervalIntegrable (fun θ => x * sin (ψ lam u θ)) volume 0 (2*π) :=
    (continuous_const.mul hs).intervalIntegrable _ _
  constructor
  · simp_rw [Real.cos_add]
    rw [intervalIntegral.integral_sub (hi _) (hj _)]
    simp [intervalIntegral.integral_const_mul, (h u hu).2, integral_sin_ψ]
  · simp_rw [Real.sin_add]
    rw [intervalIntegral.integral_add (hi _) (hj _)]
    simp [intervalIntegral.integral_const_mul, (h u hu).2, integral_sin_ψ]

/-- The velocity has zero integral for every admissible switch, including
those obtained by the constant extensions away from the strip. -/
theorem balanced.integral_V_of_mem (h : balanced lam) (c Ω : ℝ)
    {b : Strip} {t : ℝ} (ht : s χ b t ∈ Icc 0 1) :
    (∫ θ in (0:ℝ)..2*π, V c Ω χ lam b t θ) = 0 := by
  have hφ : Continuous (fun θ => Ω*t + ψ lam (s χ b t) θ) :=
    continuous_const.add (ψ_contDiff_angle lam (s χ b t)).continuous
  have hc := (Real.continuous_cos.comp hφ).smul (continuous_const (y := basis 2))
  have hs := (Real.continuous_sin.comp hφ).smul (continuous_const (y := basis 3))
  simp only [Function.comp_apply] at hc hs
  obtain ⟨h₁,h₂⟩ := h.integral_rotated ht (Ω*t)
  simp only [V]
  rw [intervalIntegral.integral_smul, intervalIntegral.integral_add
    (hc.intervalIntegrable ..) (hs.intervalIntegrable ..)]
  simp only [intervalIntegral.integral_smul_const, h₁, h₂,
    zero_smul, add_zero, smul_zero]

theorem integral_V (c Ω : ℝ) (hχ : cutoff χ) (h : balanced lam)
    {b : Strip} {t : ℝ} (ht : onStrip b t) :
    (∫ θ in (0:ℝ)..2*π, V c Ω χ lam b t θ) = 0 :=
  h.integral_V_of_mem c Ω (hχ.s_mem ht)

theorem integral_V_extendCutoff (c Ω : ℝ) (hχ : cutoff χ) (h : balanced lam)
    (b : Strip) (t : ℝ) : (∫ θ in (0:ℝ)..2*π, V c Ω (extendCutoff χ) lam b t θ) = 0 :=
  h.integral_V_of_mem c Ω (hχ.s_extendCutoff_mem b t)

theorem V_extendCutoff_eq (c Ω : ℝ) (χ lam : ℝ → ℝ) {b : Strip} {t : ℝ}
    (ht : onStrip b t) : V c Ω (extendCutoff χ) lam b t = V c Ω χ lam b t := by
  funext θ
  simp only [V, s_extendCutoff_eq χ ht]

/-- A smooth representative on the entire parameter plane agrees with the
prescribed velocity on the closed strip. No exterior values of λ are used. -/
theorem V_extendCutoff_contDiff {c : ℝ} (hc : 0 < c) (hc' : c < 1) (Ω : ℝ)
    (hχ : cutoff χ) (h : balanced lam) (b : Strip) :
    ContDiff ℝ ∞ (fun p : Plane => V c Ω (extendCutoff χ) lam b p.1 p.2) := by
  have hu := hχ.s_extendCutoff_contDiff b
  have hl := h.contDiffOn.comp_contDiff hu (hχ.s_extendCutoff_mem b)
  let u := s (extendCutoff χ) b
  have ha : ContDiff ℝ ∞ (fun p : Plane => √(a p.1 ^ 2 - c ^ 2)) := by
    apply (((Real.contDiff_cosh.comp contDiff_fst).pow 2).sub contDiff_const).sqrt
    intro p
    have := Real.one_le_cosh p.1
    dsimp
    nlinarith
  have hs : ContDiff ℝ ∞ (fun p : Plane => u p.1) := hu.comp contDiff_fst
  have hs' : ContDiff ℝ ∞ (fun p : Plane => lam (u p.1)) := hl.comp contDiff_fst
  have hφ : ContDiff ℝ ∞ (fun p : Plane => Ω * p.1 + ψ lam (u p.1) p.2) := by
    have hw : ContDiff ℝ ∞ (fun p : Plane => lam (u p.1) *
        ((1 - u p.1) * sin p.2 + u p.1 * sin (2 * p.2))) :=
      hs'.mul (((contDiff_const.sub hs).mul contDiff_snd.sin).add
        (hs.mul (contDiff_const.mul contDiff_snd).sin))
    exact (contDiff_const.mul contDiff_fst).add
      (contDiff_const.mul (Real.contDiff_arctan.comp hw))
  exact ha.smul ((hφ.cos.smul contDiff_const).add (hφ.sin.smul contDiff_const))

end IndependentApproximation
