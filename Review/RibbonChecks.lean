import Review.IndependentRibbons

set_option autoImplicit false
set_option relaxedAutoImplicit false
open Set Real
open scoped ContDiff

namespace IndependentRibbons

theorem constant_nearOne (U : ℝ) (N : ℕ) {ε : ℝ} (hε : 0 < ε) :
    nearOne U N ε (fun _ ↦ 1) := by
  refine ⟨contDiffOn_const, ?_⟩
  intro j hj u hu
  clear hj
  have hz : iteratedDerivWithin j (fun _ : ℝ ↦ (1 : ℝ) - 1) (Icc 0 U) = Function.const ℝ 0 := by
    induction j with
    | zero => simp [Function.const_def]
    | succ j ih =>
        ext v
        rw [iteratedDerivWithin_succ, ih, derivWithin_const]
        rfl
  rw [hz]
  simpa using hε

theorem nearOne_bounds {U ε u : ℝ} {N : ℕ} (hN : 1 ≤ N) (hε : ε ≤ 1 / 2)
    {ρ w : ℝ → ℝ} (hρ : nearOne U N ε ρ) (hw : nearOne U N ε w) (hu : u ∈ Icc 0 U) :
    0 < w u ∧ |derivWithin w (Icc 0 U) u| < ρ u ∧
    ∀ m : ℝ, 1 ≤ m → 0 < (ρ u)^2 - (derivWithin w (Icc 0 U) u / m)^2 := by
  have h₁ := hρ.2 0 (Nat.zero_le _) u hu
  have h₂ := hw.2 0 (Nat.zero_le _) u hu
  have h₃ := hw.2 1 hN u hu
  rw [iteratedDerivWithin_zero, abs_lt] at h₁ h₂
  rw [iteratedDerivWithin_one, derivWithin_sub_const] at h₃
  have h : |derivWithin w (Icc 0 U) u| < ρ u := by linarith
  refine ⟨by linarith, h, ?_⟩
  intro m hm
  have hm' : 0 < m := by linarith
  have hr : 0 < ρ u := by linarith
  rw [sub_pos, sq_lt_sq, abs_div, abs_of_pos hm', abs_of_pos hr, div_lt_iff₀ hm']
  exact h.trans_le (le_mul_of_one_le_right hr.le hm)

theorem end_signs (δ s : ℝ) :
    firstEnd δ (0, s) = firstLoop δ s ∧ lastEnd δ (0,s) = lastLoop δ s := by
  simp [firstEnd, lastEnd, firstLoop, lastLoop, h, z, sub_eq_add_neg]

theorem reflection_involutive : Function.Involutive reflect := by
  intro v
  ext i
  fin_cases i <;> simp [reflect]

end IndependentRibbons
