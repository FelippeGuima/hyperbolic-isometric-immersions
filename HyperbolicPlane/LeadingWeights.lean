import HyperbolicPlane.GramGrowth

/-! Global weight and rotation bounds used to normalize the leading profiles of §3.1. -/
noncomputable section
open scoped ContDiff
namespace HyperbolicPlane.Profiles

private def tanhQuot (t : ℝ) : ℝ := Real.sinh t / Real.cosh t

private theorem tanhQuot_mem (t : ℝ) : tanhQuot t ∈ Set.Icc (-1) 1 := by
  have hh := Real.sinh_lt_cosh (x := t)
  have hn := Real.sinh_lt_cosh (x := -t)
  rw [Real.sinh_neg,Real.cosh_neg] at hn
  unfold tanhQuot
  exact ⟨(le_div_iff₀ (Real.cosh_pos t)).mpr (by linarith),(div_le_iff₀ (Real.cosh_pos t)).mpr (by linarith)⟩

private theorem tanhQuot_deriv (t : ℝ) : HasDerivAt tanhQuot (1-(tanhQuot t)^2) t := by
  convert (Real.hasDerivAt_sinh t).div (Real.hasDerivAt_cosh t) (Real.cosh_pos t).ne' using 1
  dsimp [tanhQuot]; field_simp [(Real.cosh_pos t).ne']

theorem cosh_growth : ProfileGrowth 1 (fun _ (p : Plane) => Real.cosh p.1) := by
  apply ProfileGrowth.timeLift (fun _ => Real.contDiff_cosh)
  intro j
  have he : iteratedDeriv j Real.cosh = Real.cosh ∨ iteratedDeriv j Real.cosh = Real.sinh := by
    induction j with
    | zero => exact Or.inl iteratedDeriv_zero
    | succ j ih =>
      rw [iteratedDeriv_succ]
      rcases ih with hh | hh
      · exact Or.inr ((congrArg deriv hh).trans Real.deriv_cosh)
      · exact Or.inl ((congrArg deriv hh).trans Real.deriv_sinh)
  refine ⟨1,zero_lt_one,fun _ t _ => ?_⟩
  rcases he with he | he
  · simp [he,abs_of_pos (Real.cosh_pos t)]
  · simp only [he,Real.norm_eq_abs,zpow_one,one_mul]
    have hn := Real.sinh_lt_cosh (x := -t)
    rw [Real.sinh_neg,Real.cosh_neg] at hn
    exact abs_le.mpr ⟨by linarith,(Real.sinh_lt_cosh (x := t)).le⟩

/-- Every derivative of sech(t) is sech(t) times a bounded smooth function of tanh(t). -/
theorem sech_growth : ProfileGrowth (-1) (fun _ (p : Plane) => (Real.cosh p.1)⁻¹) := by
  let s := fun t : ℝ => (Real.cosh t)⁻¹
  have hs : ContDiff ℝ ∞ s := Real.contDiff_cosh.inv (fun t => (Real.cosh_pos _).ne')
  apply ProfileGrowth.timeLift (fun _ => hs)
  intro j
  have ho : ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ iteratedDeriv j s = fun t => s t * f (tanhQuot t) := by
    induction j with
    | zero => exact ⟨fun _ => 1,contDiff_const,by simp⟩
    | succ j ih =>
      obtain ⟨f,hf,he⟩ := ih
      let z := fun u : ℝ => -u*f u + deriv f u*(1-u^2)
      have hz : ContDiff ℝ ∞ z := (contDiff_id.neg.mul hf).add
        ((contDiff_infty_iff_deriv.mp hf).2.mul (contDiff_const.sub (contDiff_id.pow 2)))
      refine ⟨z,hz,?_⟩
      rw [iteratedDeriv_succ,he]
      funext t
      have hd := ((Real.hasDerivAt_cosh t).inv (Real.cosh_pos t).ne').mul
        (((hf.differentiable (by simp) _).hasDerivAt).comp t (tanhQuot_deriv t))
      refine hd.deriv.trans ?_
      dsimp [z,tanhQuot,s]; field_simp [(Real.cosh_pos t).ne'] <;> ring
  obtain ⟨f,hf,he⟩ := ho
  obtain ⟨B,hB⟩ := (isCompact_Icc (a := (-1:ℝ)) (b := 1)).exists_bound_of_continuousOn hf.continuous.continuousOn
  refine ⟨max B 1,zero_lt_one.trans_le (le_max_right ..),fun _ t _ => ?_⟩
  rw [he]
  simp only [norm_mul,Real.norm_eq_abs,s,abs_inv,abs_of_pos (Real.cosh_pos _),zpow_neg_one]
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right ((hB _ (tanhQuot_mem t)).trans (le_max_left ..)) (inv_nonneg.mpr (Real.cosh_pos _).le)

private theorem rotation_jets (speed : ℝ) (j : ℕ) :
    ∃ B > (0:ℝ), ∀ t, ‖iteratedDeriv j (fun u : ℝ => (![Real.cos (speed*u),Real.sin (speed*u)] : V 2)) t‖ ≤ B := by
  let ξ := fun u : ℝ => (![Real.cos (speed*u),Real.sin (speed*u)] : V 2)
  let v := fun x : V 2 => (![-speed*x 1,speed*x 0] : V 2)
  have hmem (t : ℝ) : ξ t ∈ Metric.closedBall 0 1 := by
    rw [Metric.mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg zero_le_one]
    intro i; fin_cases i
    · exact Real.abs_cos_le_one _
    · exact Real.abs_sin_le_one _
  have hd (t : ℝ) : HasDerivAt ξ (v (ξ t)) t := by
    apply hasDerivAt_pi.mpr
    intro i; fin_cases i
    · convert (Real.hasDerivAt_cos (speed*t)).comp t ((hasDerivAt_id t).const_mul speed) using 1
      dsimp [v,ξ]; ring
    · convert (Real.hasDerivAt_sin (speed*t)).comp t ((hasDerivAt_id t).const_mul speed) using 1
      dsimp [v,ξ]; ring
  exact compact_trajectory_jets_bounded (isCompact_closedBall _ _) hmem
    (fun x _ => (show ContDiff ℝ ∞ v by apply contDiff_pi.mpr; intro i; fin_cases i <;> simp [v] <;> fun_prop).contDiffAt)
    hd (f := id) (fun _ _ => contDiffAt_id) j

theorem rotation_growth (speed : ℝ) : ProfileGrowth 0 (fun _ (p : Plane) => (![Real.cos (speed*p.1),Real.sin (speed*p.1)] : V 2)) := by
  apply ProfileGrowth.timeLift (f := fun _ t => (![Real.cos (speed*t),Real.sin (speed*t)] : V 2))
  · intro _; apply contDiff_pi.mpr; intro i; fin_cases i <;> simp <;> fun_prop
  · intro j
    obtain ⟨B,hB,h⟩ := rotation_jets speed j
    exact ⟨B,hB,fun c t _ => by simpa using h t⟩

end HyperbolicPlane.Profiles
