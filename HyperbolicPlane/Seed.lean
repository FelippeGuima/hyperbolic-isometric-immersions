import HyperbolicPlane.Profiles

noncomputable section
open scoped ContDiff Interval
namespace HyperbolicPlane.Profiles

/-- Compatible standing constants for §3; the cutoff has both required collars. -/
def exampleSeed : Seed where
  b := 1/2
  p₀ := 1/8
  amplitude := 5*Real.pi
  χ := fun s => Real.smoothTransition (2*s-1/2)
  b_range := by norm_num
  p_pos := by norm_num
  root_margin := by
    refine ⟨1/2, by norm_num, ?_⟩
    intro t
    have h₁ := Real.arctan_lt_pi_div_two t
    have h₂ := Real.neg_pi_div_two_lt_arctan t
    have h₃ : Real.arctan t < 2 := by linarith [Real.pi_lt_four]
    have h₄ : -2 < Real.arctan t := by linarith [Real.pi_lt_four]
    nlinarith [mul_nonneg (sub_nonneg.mpr h₃.le) (show 0 ≤ Real.arctan t + 2 by linarith)]
  amplitude_gt := by linarith [Real.pi_pos]
  χ_smooth := Real.smoothTransition.contDiff.comp (by fun_prop)
  χ_ranges _ _ := ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  χ_left := fun t ht => Real.smoothTransition.zero_of_nonpos (by linarith [ht.2])
  χ_right := fun t ht => Real.smoothTransition.one_of_one_le (by linarith [ht.1])

theorem radicand_pos (s : Seed) (c t : ℝ) :
    0 < 1 - s.b^2 - (1 - c^2 / Real.cosh t^2) * (s.p₀ * Real.arctan t)^2 := by
  obtain ⟨δ, hδ, hm⟩ := s.root_margin
  have h := mul_nonneg (div_nonneg (sq_nonneg c) (sq_nonneg (Real.cosh t)))
    (sq_nonneg (s.p₀ * Real.arctan t))
  nlinarith [hm t]

/-- The translating velocity has exactly the required tt coefficient in (3.2). -/
theorem seedY_self (s : Seed) (c t : ℝ) :
    dot (seedY s c t) (seedY s c t) = 1 +
      c^2 / Real.cosh t^2 * (s.p₀ * Real.arctan t)^2 := by
  let p := s.p₀ * Real.arctan t
  let σ := Real.sqrt (1-s.b^2-(1-c^2/Real.cosh t^2)*p^2)
  have hs : σ^2 = 1-s.b^2-(1-c^2/Real.cosh t^2)*p^2 :=
    Real.sq_sqrt (radicand_pos s c t).le
  change dot ![p,s.b,σ*Real.cos t,σ*Real.sin t] ![p,s.b,σ*Real.cos t,σ*Real.sin t] = _
  simp [dot, Fin.sum_univ_four]
  change _ = 1 + c^2 / Real.cosh t^2 * p^2
  linear_combination σ^2 * Real.sin_sq_add_cos_sq t + hs

theorem seedY_translation (s : Seed) (c t : ℝ) :
    dot (seedY s c t) (c • e₁) = c * (s.p₀ * Real.arctan t) := by
  simp [dot, seedY, e₁, Fin.sum_univ_four, mul_comm]

theorem width_pos : 0 < width := by
  unfold width
  positivity

/-- Closed cells cover both ends, and at a shared endpoint either description is available. -/
theorem exists_cell (t : ℝ) : ∃ cell, belongs cell t := by
  by_cases hc : |t| ≤ width
  · exact ⟨.center, hc⟩
  have hw := width_pos
  have hg : 1 ≤ |t| / width := (le_div_iff₀ hw).mpr (by simpa using (le_of_not_ge hc))
  let j := ⌊|t| / width - 1⌋₊
  have h₁ : (j : ℝ) ≤ |t|/width-1 := Nat.floor_le (by linarith)
  have h₂ : |t|/width-1 < (j : ℝ)+1 := Nat.lt_floor_add_one _
  have hl : ((j:ℝ)+1)*width ≤ |t| := (le_div_iff₀ hw).mp (by linarith)
  have hr : |t| ≤ ((j:ℝ)+2)*width := (div_le_iff₀ hw).mp (by linarith)
  by_cases ht : 0 ≤ t
  · exact ⟨.positive j, by simpa [belongs, abs_of_nonneg ht] using And.intro hl hr⟩
  · exact ⟨.negative j, by simpa [belongs, abs_of_neg (lt_of_not_ge ht)] using And.intro hl hr⟩

theorem cellAt_spec (t : ℝ) : belongs (cellAt t) t := by
  simp only [cellAt, dif_pos (exists_cell t)]
  exact Classical.choose_spec (exists_cell t)

theorem multiplier_pos (cell : Cell) : 0 < multiplier cell := by
  cases cell <;> simp [multiplier]

/-- The minimizer equation whose existence and uniqueness are required on page 3. -/
def TiltStatement : Prop :=
  ∀ (A s : ℝ), 4 * Real.pi < A → s ∈ Set.Icc (0:ℝ) 1 →
    ∀ η : V 2, dot η η ≤ (1/4 : ℝ)^2 →
      ∃! ℓ : V 2, mean (fun u => density A s ℓ u • template A s u) = η

end HyperbolicPlane.Profiles

namespace HyperbolicPlane.Profiles

theorem seedY_continuous (s : Seed) (c : ℝ) : Continuous (seedY s c) := by
  have hat := Real.continuous_arctan
  have hn (x : ℝ) : Real.cosh x ^ 2 ≠ 0 := pow_ne_zero _ (Real.cosh_pos x).ne'
  apply continuous_pi
  intro i
  fin_cases i <;> simp [seedY] <;> fun_prop (disch := exact hn)

theorem gamma_hasDerivAt (s : Seed) (c t : ℝ) :
    HasDerivAt (gamma s c) (seedY s c t) t :=
  intervalIntegral.integral_hasDerivAt_right ((seedY_continuous s c).intervalIntegrable 0 t)
    ((seedY_continuous s c).stronglyMeasurableAtFilter _ _) (seedY_continuous s c).continuousAt

theorem gamma_continuous (s : Seed) (c : ℝ) : Continuous (gamma s c) :=
  continuous_iff_continuousAt.mpr (fun t => (gamma_hasDerivAt s c t).continuousAt)

theorem gamma_second (s : Seed) (c t : ℝ) : gamma s c t 1 = t*s.b := by
  let pr := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) (1 : Fin 4)
  change pr (∫ u in (0:ℝ)..t, seedY s c u) = _
  rw [← pr.intervalIntegral_comp_comm ((seedY_continuous s c).intervalIntegrable ..)]
  simp [pr, seedY]

end HyperbolicPlane.Profiles
