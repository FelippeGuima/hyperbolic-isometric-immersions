import HyperbolicPlane.Seed

/-! Uniform bounds for the translating seed and all its time derivatives in §3. -/

noncomputable section
open scoped ContDiff
namespace HyperbolicPlane.Profiles

/-- Along a compact trajectory of a smooth vector field, every derivative of a smooth
observation is bounded. Smoothness is required in the ambient space at each point of the
compact set, so the set may contain boundary points. -/
theorem compact_trajectory_jets_bounded
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {K : Set E} (hK : IsCompact K) {ξ : ℝ → E} (hξ : ∀ t, ξ t ∈ K)
    {v : E → E} (hv : ∀ x ∈ K, ContDiffAt ℝ ∞ v x)
    (hODE : ∀ t, HasDerivAt ξ (v (ξ t)) t)
    {f : E → F} (hf : ∀ x ∈ K, ContDiffAt ℝ ∞ f x) (j : ℕ) :
    ∃ B > (0 : ℝ), ∀ t : ℝ, ‖iteratedDeriv j (f ∘ ξ) t‖ ≤ B := by
  have obs (n : ℕ) : ∃ g : E → F, (∀ x ∈ K, ContDiffAt ℝ ∞ g x) ∧
      iteratedDeriv n (f ∘ ξ) = g ∘ ξ := by
    induction n with
    | zero => exact ⟨f, hf, iteratedDeriv_zero⟩
    | succ n ih =>
      obtain ⟨g, hg, he⟩ := ih
      refine ⟨fun x => fderiv ℝ g x (v x), fun x hx =>
        ((hg x hx).fderiv_right (by simp)).clm_apply (hv x hx), ?_⟩
      rw [iteratedDeriv_succ, he]
      funext t
      exact (((hg _ (hξ t)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t (hODE t)).deriv
  obtain ⟨g, hg, he⟩ := obs j
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn
    (fun x hx => (hg x hx).continuousAt.continuousWithinAt)
  exact ⟨max C 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun t => by
    rw [he]
    exact (hC _ (hξ t)).trans (le_max_left _ _)⟩

private def seedTrajectory (t : ℝ) : V 4 :=
  ![Real.arctan t, Real.sinh t / Real.cosh t, Real.cos t, Real.sin t]

private def seedField (x : V 4) : V 4 :=
  ![(Real.cos (x 0))^2, 1 - (x 1)^2, -x 3, x 2]

private theorem seedTrajectory_ode (t : ℝ) :
    HasDerivAt seedTrajectory (seedField (seedTrajectory t)) t := by
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i
  · change HasDerivAt Real.arctan ((Real.cos (Real.arctan t))^2) t
    rw [Real.cos_sq_arctan]
    exact Real.hasDerivAt_arctan t
  · change HasDerivAt (fun u => Real.sinh u / Real.cosh u)
      (1 - (Real.sinh t / Real.cosh t)^2) t
    convert (Real.hasDerivAt_sinh t).div (Real.hasDerivAt_cosh t) (Real.cosh_pos t).ne' using 1
    field_simp [(Real.cosh_pos t).ne']
  · exact Real.hasDerivAt_cos t
  · exact Real.hasDerivAt_sin t

private theorem seedTrajectory_mem_ball (t : ℝ) :
    seedTrajectory t ∈ Metric.closedBall 0 2 := by
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  intro i
  fin_cases i
  · change |Real.arctan t| ≤ 2
    exact abs_le.mpr ⟨by linarith [Real.neg_pi_div_two_lt_arctan t, Real.pi_lt_four],
      by linarith [Real.arctan_lt_pi_div_two t, Real.pi_lt_four]⟩
  · change |Real.sinh t / Real.cosh t| ≤ 2
    rw [abs_div, abs_of_pos (Real.cosh_pos t), div_le_iff₀ (Real.cosh_pos t)]
    have h := Real.sinh_lt_cosh (x := t)
    have hn := Real.sinh_lt_cosh (x := -t)
    rw [Real.sinh_neg, Real.cosh_neg] at hn
    exact abs_le.mpr ⟨by linarith [Real.cosh_pos t], by linarith [Real.cosh_pos t]⟩
  · exact (Real.abs_cos_le_one t).trans (by norm_num)
  · exact (Real.abs_sin_le_one t).trans (by norm_num)

private def seedRadicand (s : Seed) (c : ℝ) (x : V 4) : ℝ :=
  1 - s.b^2 - (1 - c^2 * (1 - (x 1)^2)) * (s.p₀ * x 0)^2

private theorem seedRadicand_on_trajectory (s : Seed) (c t : ℝ) :
    seedRadicand s c (seedTrajectory t) =
      1 - s.b^2 - (1 - c^2 / Real.cosh t^2) * (s.p₀ * Real.arctan t)^2 := by
  change 1 - s.b^2 - (1 - c^2 * (1 - (Real.sinh t / Real.cosh t)^2)) *
    (s.p₀ * Real.arctan t)^2 = _
  have hid : 1 - (Real.sinh t / Real.cosh t)^2 = 1 / Real.cosh t^2 := by
    field_simp [(Real.cosh_pos t).ne']
    nlinarith [Real.cosh_sq_sub_sinh_sq t]
  rw [hid]
  ring

/-- The translating velocity and every fixed time derivative are uniformly bounded for all
time. The bound may depend on the seed, the translation speed and the derivative order. -/
theorem seedY_jets_bounded (s : Seed) (c : ℝ) (j : ℕ) :
    ∃ B > (0 : ℝ), ∀ t : ℝ, ‖iteratedDeriv j (seedY s c) t‖ ≤ B := by
  obtain ⟨δ, hδ, hm⟩ := s.root_margin
  let K := Metric.closedBall (0 : V 4) 2 ∩ {x | δ ≤ seedRadicand s c x}
  have hR : ContDiff ℝ ∞ (seedRadicand s c) := by unfold seedRadicand; fun_prop
  have hK : IsCompact K := (isCompact_closedBall _ _).inter_right
    (isClosed_le continuous_const hR.continuous)
  have hmem (t : ℝ) : seedTrajectory t ∈ K := by
    refine ⟨seedTrajectory_mem_ball t, ?_⟩
    change δ ≤ seedRadicand s c (seedTrajectory t)
    rw [seedRadicand_on_trajectory]
    nlinarith [hm t, mul_nonneg (div_nonneg (sq_nonneg c) (sq_nonneg (Real.cosh t)))
      (sq_nonneg (s.p₀ * Real.arctan t))]
  let f := fun x : V 4 =>
    ![s.p₀ * x 0, s.b, Real.sqrt (seedRadicand s c x) * x 2, Real.sqrt (seedRadicand s c x) * x 3]
  have he : seedY s c = f ∘ seedTrajectory := by
    funext t
    simp only [Function.comp_apply, f, seedRadicand_on_trajectory]
    rfl
  rw [he]
  apply compact_trajectory_jets_bounded hK hmem (v := seedField) _ seedTrajectory_ode _ j
  · intro x hx
    apply (contDiff_pi.mpr ?_ : ContDiff ℝ ∞ seedField).contDiffAt
    intro i
    fin_cases i <;> simp [seedField] <;> fun_prop
  · intro x hx
    have hpos : 0 < seedRadicand s c x := hδ.trans_le hx.2
    have hs := hR.contDiffAt.sqrt hpos.ne'
    apply contDiffAt_pi.mpr
    intro i
    fin_cases i
    · exact contDiffAt_const.mul (by fun_prop : ContDiffAt ℝ ∞ (fun z : V 4 => z 0) x)
    · exact contDiffAt_const
    · exact hs.mul (by fun_prop : ContDiffAt ℝ ∞ (fun z : V 4 => z 2) x)
    · exact hs.mul (by fun_prop : ContDiffAt ℝ ∞ (fun z : V 4 => z 3) x)

end HyperbolicPlane.Profiles
