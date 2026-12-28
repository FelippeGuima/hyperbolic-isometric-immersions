import HyperbolicPlane.Profiles

/-! The angular template and its tilted measures from Section 3. -/

noncomputable section

open Set Real
open scoped BigOperators Interval

namespace HyperbolicPlane.Profiles

/-- Each angle in a complete turn is already attained on the first quarter-period. -/
theorem template_covers_angle {A s θ : ℝ} (hA : 4 * π < A) (hs : s ∈ Icc 0 1)
    (hθ : θ ∈ Icc 0 (2 * π)) :
    ∃ u ∈ Icc 0 (π / 2), template A s u = ![cos θ, sin θ] := by
  let α := fun u : ℝ => A * ((1 - s) * cos u + s * cos (2 * u))
  have hcont : Continuous α := by dsimp [α]; fun_prop
  have hleft : α 0 = A := by simp [α]
  have hright : α (π / 2) = -(A * s) := by
    simp [α, show 2 * (π / 2) = π by ring]
  have hbound : θ ∈ Icc (α (π / 2)) (α 0) := by
    rw [hright, hleft]
    exact ⟨by nlinarith [mul_nonneg (show 0 ≤ A by linarith [pi_pos]) hs.1, hθ.1],
      by linarith [hθ.2, pi_pos]⟩
  obtain ⟨u, hu, hα⟩ := intermediate_value_Icc' (by positivity : 0 ≤ π / 2)
    hcont.continuousOn hbound
  exact ⟨u, hu, by change ![cos (α u), sin (α u)] = _; rw [hα]⟩

/-- Coverage on a full half-period for every real extension of the switch. -/
theorem template_covers_half_period {A s θ : ℝ} (hA : 4 * π < A)
    (hθ : θ ∈ Icc 0 (2 * π)) :
    ∃ u ∈ Icc 0 π, template A s u = ![cos θ, sin θ] := by
  let α := fun u : ℝ => A * ((1 - s) * cos u + s * cos (2*u))
  have hc : Continuous α := by dsimp [α]; fun_prop
  have h0 : α 0 = A := by simp [α]
  have hA0 : 0 ≤ A := by linarith [pi_pos]
  have hend : ∃ v ∈ Icc (0:ℝ) π, α v ≤ 0 := by
    by_cases hs : 0 ≤ s
    · refine ⟨π/2, ⟨by positivity, by linarith [pi_pos]⟩, ?_⟩
      simpa [α, show 2*(π/2)=π by ring] using neg_nonpos.mpr (mul_nonneg hA0 hs)
    · refine ⟨π, ⟨pi_pos.le, le_rfl⟩, ?_⟩
      simp only [α, cos_pi, cos_two_pi, mul_neg_one, mul_one]
      exact mul_nonpos_of_nonneg_of_nonpos hA0 (by linarith)
  obtain ⟨v, hv, he⟩ := hend
  obtain ⟨u, hu, huα⟩ := intermediate_value_Icc' hv.1 hc.continuousOn
    (show θ ∈ Icc (α v) (α 0) from ⟨he.trans hθ.1, by rw [h0]; linarith [hθ.2, pi_pos]⟩)
  exact ⟨u, ⟨hu.1, hu.2.trans hv.2⟩, by change ![cos (α u), sin (α u)] = _; rw [huα]⟩

theorem template_continuous (A s : ℝ) : Continuous (template A s) := by
  apply continuous_pi
  intro i
  fin_cases i <;> simp [template] <;> fun_prop

private theorem dot_template_continuous (A s : ℝ) (v : V 2) :
    Continuous (fun u => dot v (template A s u)) := by
  unfold dot
  exact continuous_finset_sum _ fun i _ => continuous_const.mul
    ((continuous_apply i).comp (template_continuous A s))

private theorem mean_pos_of_witness {f : ℝ → ℝ} (hf : Continuous f) (h : ∀ u, 0 ≤ f u)
    (hp : ∃ u ∈ Icc 0 (2 * π), 0 < f u) : 0 < mean f := by
  unfold mean
  exact mul_pos (by positivity) (intervalIntegral.integral_pos (by positivity) hf.continuousOn
    (fun u _ => h u) hp)

theorem partition_pos (A s : ℝ) (ℓ : V 2) :
    0 < mean (fun u => exp (dot ℓ (template A s u))) :=
  mean_pos_of_witness (Real.continuous_exp.comp (dot_template_continuous A s ℓ))
    (fun u => (exp_pos _).le) ⟨0, ⟨le_rfl, by positivity⟩, exp_pos _⟩

theorem density_pos (A s : ℝ) (ℓ : V 2) (u : ℝ) : 0 < density A s ℓ u :=
  div_pos (exp_pos _) (partition_pos _ _ _)

theorem density_continuous (A s : ℝ) (ℓ : V 2) : Continuous (density A s ℓ) :=
  (Real.continuous_exp.comp (dot_template_continuous A s ℓ)).div_const _

theorem mean_density (A s : ℝ) (ℓ : V 2) : mean (density A s ℓ) = 1 := by
  let f := fun u => exp (dot ℓ (template A s u))
  change (2 * π)⁻¹ * (∫ u in (0:ℝ)..2 * π, f u / mean f) = 1
  rw [intervalIntegral.integral_div]
  have hne : mean f ≠ 0 := (partition_pos A s ℓ).ne'
  rw [← mul_div_assoc]
  exact div_self hne

/-- A nonzero linear form cannot be constant along the closed angular curve. -/
theorem exists_dot_template_ne_all_switches {A s : ℝ} (hA : 4 * π < A)
    {v : V 2} (hv : v ≠ 0) (b : ℝ) :
    ∃ u ∈ Icc 0 (2 * π), dot v (template A s u) ≠ b := by
  by_contra! h
  have hc (θ : ℝ) (hθ : θ ∈ Icc 0 (2 * π)) : dot v ![cos θ, sin θ] = b := by
    obtain ⟨u, hu, hwt⟩ := template_covers_half_period hA hθ
    rw [← hwt]
    exact h u ⟨hu.1, by linarith [hu.2, pi_pos]⟩
  have h₁ := hc 0 ⟨le_rfl, by positivity⟩
  have h₂ := hc π ⟨pi_pos.le, by linarith [pi_pos]⟩
  have h₃ := hc (π / 2) ⟨by positivity, by linarith [pi_pos]⟩
  simp [dot, Fin.sum_univ_two] at h₁ h₂ h₃
  apply hv
  ext i
  fin_cases i <;> simp <;> linarith

/-- Strict positivity of each directional covariance, even about any specified center. -/
theorem tilted_variance_pos_all_switches {A s : ℝ} (hA : 4 * π < A)
    (ℓ : V 2) {v : V 2} (hv : v ≠ 0) (b : ℝ) :
    0 < mean (fun u => density A s ℓ u * (dot v (template A s u) - b)^2) := by
  apply mean_pos_of_witness
  · exact (density_continuous _ _ _).mul (((dot_template_continuous _ _ _).sub
      continuous_const).pow 2)
  · intro u
    exact mul_nonneg (density_pos _ _ _ _).le (sq_nonneg _)
  · obtain ⟨u, hu, hne⟩ := exists_dot_template_ne_all_switches (s := s) hA hv b
    exact ⟨u, hu, mul_pos (density_pos _ _ _ _) (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))⟩

private theorem mean_sub_scalar {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    mean (fun u => f u - g u) = mean f - mean g := by
  simp [mean, intervalIntegral.integral_sub (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _),
    mul_sub]

private theorem mean_affine_test (A s : ℝ) (ℓ v : V 2) (c : ℝ) :
    mean (fun u => density A s ℓ u * (dot v (template A s u) - c)) =
      dot v (mean (fun u => density A s ℓ u • template A s u)) - c := by
  let L : V 2 →L[ℝ] ℝ := v 0 • ContinuousLinearMap.proj 0 + v 1 • ContinuousLinearMap.proj 1
  have hL (w : V 2) : L w = dot v w := by simp [L, dot, Fin.sum_univ_two]
  let f := fun u => density A s ℓ u • template A s u
  have hf : Continuous f := (density_continuous _ _ _).smul (template_continuous _ _)
  have hLin : mean (fun u => L (f u)) = L (mean f) := by
    simp only [mean, map_smul, L.intervalIntegral_comp_comm (hf.intervalIntegrable _ _)]
  have hmass : mean (fun u => c * density A s ℓ u) = c := by
    calc
      _ = c * mean (density A s ℓ) := by
        simp [mean, intervalIntegral.integral_const_mul]; ring
      _ = c := by rw [mean_density, mul_one]
  calc
    _ = mean (fun u => L (f u) - c * density A s ℓ u) := by
      congr 1
      funext u
      simp [f, hL, dot, Fin.sum_univ_two]; ring
    _ = mean (fun u => L (f u)) - mean (fun u => c * density A s ℓ u) :=
      mean_sub_scalar (L.continuous.comp hf) (continuous_const.mul (density_continuous _ _ _))
    _ = _ := by rw [hLin, hmass, hL]

/-- Equality of the tilted barycenters implies equality of the two tilting vectors. -/
theorem tilted_mean_injective_all_switches {A s : ℝ} (hA : 4 * π < A) :
    Function.Injective (fun ℓ : V 2 => mean (fun u => density A s ℓ u • template A s u)) := by
  intro a b hab
  by_contra hne
  let v := a - b
  let Z := fun ℓ : V 2 => mean (fun u => exp (dot ℓ (template A s u)))
  let e := fun (ℓ : V 2) u => dot ℓ (template A s u) - log (Z ℓ)
  let c := log (Z a) - log (Z b)
  let q := fun u => dot v (template A s u) - c
  have hq (u : ℝ) : q u = e a u - e b u := by
    simp [q, v, e, c, dot, Fin.sum_univ_two]; ring
  have hd (ℓ : V 2) (u : ℝ) : density A s ℓ u = exp (e ℓ u) := by
    simp [e, density, exp_sub, exp_log (show 0 < Z ℓ from partition_pos A s ℓ), Z]
  have hterm (u : ℝ) (hn : q u ≠ 0) :
      0 < (density A s a u - density A s b u) * q u := by
    rw [hd, hd, hq]
    rw [hq, sub_ne_zero] at hn
    obtain ht | ht := lt_or_gt_of_ne hn
    · exact mul_pos_of_neg_of_neg (sub_neg.mpr (exp_lt_exp.mpr ht)) (sub_neg.mpr ht)
    · exact mul_pos (sub_pos.mpr (exp_lt_exp.mpr ht)) (sub_pos.mpr ht)
  have hqc : Continuous q := (dot_template_continuous _ _ _).sub continuous_const
  have hpos : 0 < mean (fun u => (density A s a u - density A s b u) * q u) := by
    apply mean_pos_of_witness (((density_continuous _ _ _).sub (density_continuous _ _ _)).mul hqc)
    · intro u
      by_cases hz : q u = 0
      · simp [hz]
      · exact (hterm u hz).le
    · obtain ⟨u, hu, hw⟩ := exists_dot_template_ne_all_switches (s := s) hA (sub_ne_zero.mpr hne) c
      exact ⟨u, hu, hterm u (sub_ne_zero.mpr hw)⟩
  simp_rw [sub_mul] at hpos
  rw [mean_sub_scalar ((density_continuous _ _ _).mul hqc)
    ((density_continuous _ _ _).mul hqc)] at hpos
  change 0 < mean (fun u => density A s a u * (dot v (template A s u) - c)) -
    mean (fun u => density A s b u * (dot v (template A s u) - c)) at hpos
  dsimp only at hab
  rw [mean_affine_test, mean_affine_test, hab] at hpos
  linarith

/-- The bias disk lies strictly inside the convex hull of the angular velocities. -/
private theorem exists_positive_direction {A s : ℝ} (hA : 4 * π < A)
    {η : V 2} (hη : dot η η ≤ (1/4 : ℝ)^2) {v : V 2} (hv : v ≠ 0) :
    ∃ u ∈ Icc 0 (2 * π), 0 < dot v (template A s u) - dot v η := by
  by_contra! hn
  have hc (θ : ℝ) (hθ : θ ∈ Icc 0 (2 * π)) : dot v ![cos θ, sin θ] ≤ dot v η := by
    obtain ⟨u, hu, hwt⟩ := template_covers_half_period hA hθ
    rw [← hwt]
    linarith [hn u ⟨hu.1, by linarith [hu.2, pi_pos]⟩]
  have h₁ := hc 0 ⟨le_rfl, by positivity⟩
  have h₂ := hc π ⟨pi_pos.le, by linarith [pi_pos]⟩
  have h₃ := hc (π / 2) ⟨by positivity, by linarith [pi_pos]⟩
  have h₄ := hc (π / 2 + π) ⟨by positivity, by linarith [pi_pos]⟩
  simp [dot, Fin.sum_univ_two, cos_add_pi, sin_add_pi] at h₁ h₂ h₃ h₄ hη
  have he (i : Fin 2) : |η i| ≤ 1/4 := by
    apply abs_le.mpr
    fin_cases i <;> constructor <;> dsimp <;> nlinarith [sq_nonneg (η 0), sq_nonneg (η 1)]
  have hprod (i : Fin 2) : v i * η i ≤ |v i| * (1/4) :=
    (le_abs_self _).trans ((abs_mul _ _).le.trans (mul_le_mul_of_nonneg_left (he i) (abs_nonneg _)))
  have ha : |v 0| ≤ v 0 * η 0 + v 1 * η 1 := abs_le.mpr ⟨by linarith, h₁⟩
  have hb : |v 1| ≤ v 0 * η 0 + v 1 * η 1 := abs_le.mpr ⟨by linarith, h₃⟩
  apply hv
  ext i
  have hz : |v 0| + |v 1| ≤ 0 := by linarith [hprod 0, hprod 1]
  fin_cases i <;> simp <;> apply abs_eq_zero.mp <;> linarith [abs_nonneg (v 0), abs_nonneg (v 1)]

private def biasTest (A s : ℝ) (η v : V 2) (u : ℝ) :=
  dot v (template A s u) - dot v η

private theorem biasTest_continuous (A s : ℝ) (η : V 2) :
    Continuous (Function.uncurry (biasTest A s η)) := by
  unfold Function.uncurry biasTest dot
  apply Continuous.sub
  · apply continuous_finset_sum
    intro i _
    exact ((continuous_apply i).comp continuous_fst).mul
      (((continuous_apply i).comp (template_continuous A s)).comp continuous_snd)
  · apply continuous_finset_sum
    intro i _
    exact ((continuous_apply i).comp continuous_fst).mul continuous_const

private theorem continuous_mean_params {X : Type*} [TopologicalSpace X] [FirstCountableTopology X]
    {f : X → ℝ → ℝ} (hf : Continuous f.uncurry) : Continuous (fun x => mean (f x)) := by
  unfold mean
  exact continuous_const.smul
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hf 0 (2 * π))

/-- The shifted partition function whose stationary points solve the tilt equation. -/
def shiftedPartition (A s : ℝ) (η v : V 2) :=
  mean (fun u => exp (biasTest A s η v u))

/-- Coercivity of the shifted partition function on the parameter plane. -/
theorem shiftedPartition_coercive_all_switches {A s : ℝ} (hA : 4 * π < A)
    {η : V 2} (hη : dot η η ≤ (1/4 : ℝ)^2) :
    ∃ m > (0 : ℝ), ∀ v, m * ‖v‖ ≤ shiftedPartition A s η v := by
  let P := fun v : V 2 => mean (fun u => max (biasTest A s η v u) 0)
  have hc : Continuous P := continuous_mean_params ((biasTest_continuous A s η).max continuous_const)
  have hp {v : V 2} (hv : v ≠ 0) : 0 < P v := by
    apply mean_pos_of_witness (((biasTest_continuous A s η).comp
      (continuous_const.prodMk continuous_id)).max continuous_const)
    · exact fun u => le_max_right _ _
    · obtain ⟨u, hu, hh⟩ := exists_positive_direction (s := s) hA hη hv
      exact ⟨u, hu, hh.trans_le (le_max_left _ _)⟩
  have hnorm : ‖(![1, 1] : V 2)‖ = 1 := by
    change ‖(1 : V 2)‖ = 1
    exact norm_one
  have hsphere : (Metric.sphere (0 : V 2) 1).Nonempty :=
    ⟨![1,1], by simpa [Metric.mem_sphere, dist_zero_right] using hnorm⟩
  obtain ⟨z, hz, hmin⟩ := (isCompact_sphere (0 : V 2) 1).exists_isMinOn hsphere hc.continuousOn
  have hz' : z ≠ 0 := by intro he; simp [he] at hz
  refine ⟨P z, hp hz', fun v => ?_⟩
  have hmajor : P v ≤ shiftedPartition A s η v := by
    unfold P shiftedPartition mean
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply intervalIntegral.integral_mono (by positivity)
      ((((biasTest_continuous A s η).comp (continuous_const.prodMk continuous_id)).max
        continuous_const).intervalIntegrable _ _)
      ((Real.continuous_exp.comp ((biasTest_continuous A s η).comp
        (continuous_const.prodMk continuous_id))).intervalIntegrable _ _)
    intro u
    change max (biasTest A s η v u) 0 ≤ exp (biasTest A s η v u)
    exact max_le (by linarith [add_one_le_exp (biasTest A s η v u)]) (exp_pos _).le
  apply le_trans _ hmajor
  by_cases hv : v = 0
  · subst v
    simp [P, biasTest, dot, mean]
  have hn : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let w := ‖v‖⁻¹ • v
  have hw : w ∈ Metric.sphere (0 : V 2) 1 := by
    simp [w, norm_smul, hn.ne']
  have hpospart (u : ℝ) : max (biasTest A s η w u) 0 = ‖v‖⁻¹ * max (biasTest A s η v u) 0 := by
    have he : biasTest A s η w u = ‖v‖⁻¹ * biasTest A s η v u := by
      simp [biasTest, dot, Fin.sum_univ_two, w]; ring
    rw [he, mul_max_of_nonneg _ _ (inv_pos.mpr hn).le, mul_zero]
  have hscale : P w = ‖v‖⁻¹ * P v := by
    simp [P, mean, hpospart, intervalIntegral.integral_const_mul]; ring
  have hle : P z ≤ P w := hmin hw
  rw [hscale] at hle
  calc
    P z * ‖v‖ ≤ (‖v‖⁻¹ * P v) * ‖v‖ := mul_le_mul_of_nonneg_right hle hn.le
    _ = P v := by field_simp

open Filter MeasureTheory Metric
open scoped Topology

/-- Differentiate the partition function on an affine line. -/
private theorem hasDerivAt_mean_exp_line {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    HasDerivAt (fun r : ℝ => mean (fun u => exp (f u + r * g u)))
      (mean (fun u => exp (f u) * g u)) 0 := by
  let F := fun r u : ℝ => exp (f u + r * g u)
  let D := fun r u : ℝ => F r u * g u
  let B := fun u : ℝ => exp (f u + |g u|) * |g u|
  have hF (r : ℝ) : Continuous (F r) :=
    Real.continuous_exp.comp (hf.add (continuous_const.mul hg))
  have hD (r : ℝ) : Continuous (D r) := (hF r).mul hg
  have hB : Continuous B := (Real.continuous_exp.comp (hf.add hg.abs)).mul hg.abs
  have hbound (u r : ℝ) (hr : r ∈ Metric.ball (0 : ℝ) 1) : ‖D r u‖ ≤ B u := by
    have hr' : |r| ≤ 1 := (show |r| < 1 by simpa [Metric.mem_ball, Real.dist_eq] using hr).le
    have hrg : r * g u ≤ |g u| := calc
      _ ≤ |r| * |g u| := by rw [← abs_mul]; exact le_abs_self _
      _ ≤ 1 * |g u| := mul_le_mul_of_nonneg_right hr' (abs_nonneg _)
      _ = _ := one_mul _
    simp only [D, F, B, Real.norm_eq_abs, abs_mul, abs_of_pos (exp_pos _)]
    exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr (by linarith)) (abs_nonneg _)
  have hder (u r : ℝ) : HasDerivAt (fun r => F r u) (D r u) r := by
    simpa [D, F] using (((hasDerivAt_const r (f u)).add ((hasDerivAt_id r).mul_const (g u))).exp)
  have hi := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (a := 0) (b := 2*π) (x₀ := 0) (ε := 1) (by norm_num)
    (Eventually.of_forall (fun r => (hF r).aestronglyMeasurable))
    ((hF 0).intervalIntegrable _ _) (hD 0).aestronglyMeasurable
    (ae_of_all _ (fun u _ r hr => hbound u r hr)) (hB.intervalIntegrable _ _)
    (ae_of_all _ (fun u _ r _ => hder u r))).2
  simpa [mean, D, F] using hi.const_mul ((2 * π)⁻¹)

theorem exists_tilted_mean_all_switches {A s : ℝ} (hA : 4 * π < A)
    {η : V 2} (hη : dot η η ≤ (1/4 : ℝ)^2) :
    ∃ ℓ : V 2, mean (fun u => density A s ℓ u • template A s u) = η := by
  have hp : Continuous (shiftedPartition A s η) :=
    continuous_mean_params (Real.continuous_exp.comp (biasTest_continuous A s η))
  obtain ⟨m, hm, hlow⟩ := shiftedPartition_coercive_all_switches (s := s) hA hη
  obtain ⟨v, hmin⟩ := hp.exists_forall_le_of_isBounded 0 (by
    apply isBounded_iff_forall_norm_le.mpr
    refine ⟨shiftedPartition A s η 0 / m, fun w hw => (le_div_iff₀ hm).mpr ?_⟩
    exact (mul_comm _ _).le.trans ((hlow w).trans hw))
  refine ⟨v, ?_⟩
  have hstationary (d : V 2) :
      dot d (mean (fun u => density A s v u • template A s u)) = dot d η := by
    let f := biasTest A s η v
    let g := biasTest A s η d
    have hline (r : ℝ) (u : ℝ) : biasTest A s η (v + r • d) u = f u + r * g u := by
      simp [f, g, biasTest, dot, Fin.sum_univ_two]; ring
    have hloc : IsLocalMin (fun r : ℝ => mean (fun u => exp (f u + r * g u))) 0 := by
      apply Eventually.of_forall
      intro r
      simpa [shiftedPartition, hline, f] using hmin (v + r • d)
    have hder := hasDerivAt_mean_exp_line (f := f) (g := g)
      ((biasTest_continuous A s η).comp (continuous_const.prodMk continuous_id))
      ((biasTest_continuous A s η).comp (continuous_const.prodMk continuous_id))
    have hzero := hder.deriv.symm.trans hloc.deriv_eq_zero
    let Z := mean (fun u => exp (dot v (template A s u)))
    let K := Z / exp (dot v η)
    have hK : 0 < K := div_pos (partition_pos _ _ _) (exp_pos _)
    have he (u : ℝ) : exp (f u) * g u = K * (density A s v u * g u) := by
      simp only [f, biasTest, exp_sub, K, density]
      change _ = Z / _ * (exp _ / Z * _)
      field_simp [show Z ≠ 0 from (partition_pos A s v).ne']
    simp_rw [he] at hzero
    have hh : K * mean (fun u => density A s v u * g u) = 0 := by
      unfold mean at hzero ⊢
      rw [intervalIntegral.integral_const_mul] at hzero
      simpa only [smul_eq_mul, ← mul_assoc, mul_comm K ((2 * π)⁻¹)] using hzero
    have hmart := (mul_eq_zero.mp hh).resolve_left hK.ne'
    change mean (fun u => density A s v u * (dot d (template A s u) - dot d η)) = 0 at hmart
    exact sub_eq_zero.mp ((mean_affine_test A s v d (dot d η)).symm.trans hmart)
  have h₀ := hstationary ![1,0]
  have h₁ := hstationary ![0,1]
  simp [dot, Fin.sum_univ_two] at h₀ h₁
  ext i
  fin_cases i
  · exact h₀
  · exact h₁

/-- Existence, uniqueness, and validity of the choice used by the reference construction. -/
theorem existsUnique_tilted_mean_all_switches {A s : ℝ} (hA : 4 * π < A)
    {η : V 2} (hη : dot η η ≤ (1/4 : ℝ)^2) :
    ∃! ℓ : V 2, mean (fun u => density A s ℓ u • template A s u) = η := by
  obtain ⟨ℓ, hℓ⟩ := exists_tilted_mean_all_switches (s := s) hA hη
  exact ⟨ℓ, hℓ, fun w hw => tilted_mean_injective_all_switches (s := s) hA (hw.trans hℓ.symm)⟩

theorem tilt_spec_all_switches {A s : ℝ} (hA : 4 * π < A)
    {η : V 2} (hη : dot η η ≤ (1/4 : ℝ)^2) :
    mean (fun u => density A s (tilt A s η) u • template A s u) = η :=
  Classical.epsilon_spec (exists_tilted_mean_all_switches (s := s) hA hη)

theorem exists_dot_template_ne {A s : ℝ} (hA : 4 * π < A) (_hs : s ∈ Icc 0 1)
    {v : V 2} (hv : v ≠ 0) (b : ℝ) :
    ∃ u ∈ Icc 0 (2 * π), dot v (template A s u) ≠ b :=
  exists_dot_template_ne_all_switches (s := s) hA hv b

theorem tilted_variance_pos {A s : ℝ} (hA : 4 * π < A) (_hs : s ∈ Icc 0 1)
    (ℓ : V 2) {v : V 2} (hv : v ≠ 0) (b : ℝ) :
    0 < mean (fun u => density A s ℓ u * (dot v (template A s u) - b)^2) :=
  tilted_variance_pos_all_switches (s := s) hA ℓ hv b

theorem tilted_mean_injective {A s : ℝ} (hA : 4 * π < A) (_hs : s ∈ Icc 0 1) :
    Function.Injective (fun ℓ : V 2 => mean (fun u => density A s ℓ u • template A s u)) :=
  tilted_mean_injective_all_switches (s := s) hA 

theorem shiftedPartition_coercive {A s : ℝ} (hA : 4 * π < A) (_hs : s ∈ Icc 0 1)
    {η : V 2} (hη : dot η η ≤ (1/4 : ℝ)^2) :
    ∃ m > (0 : ℝ), ∀ v, m * ‖v‖ ≤ shiftedPartition A s η v :=
  shiftedPartition_coercive_all_switches (s := s) hA hη

theorem exists_tilted_mean {A s : ℝ} (hA : 4 * π < A) (_hs : s ∈ Icc 0 1)
    {η : V 2} (hη : dot η η ≤ (1/4 : ℝ)^2) :
    ∃ ℓ : V 2, mean (fun u => density A s ℓ u • template A s u) = η :=
  exists_tilted_mean_all_switches (s := s) hA hη

theorem existsUnique_tilted_mean {A s : ℝ} (hA : 4 * π < A) (_hs : s ∈ Icc 0 1)
    {η : V 2} (hη : dot η η ≤ (1/4 : ℝ)^2) :
    ∃! ℓ : V 2, mean (fun u => density A s ℓ u • template A s u) = η :=
  existsUnique_tilted_mean_all_switches (s := s) hA hη

theorem tilt_spec {A s : ℝ} (hA : 4 * π < A) (_hs : s ∈ Icc 0 1)
    {η : V 2} (hη : dot η η ≤ (1/4 : ℝ)^2) :
    mean (fun u => density A s (tilt A s η) u • template A s u) = η :=
  tilt_spec_all_switches (s := s) hA hη

end HyperbolicPlane.Profiles
