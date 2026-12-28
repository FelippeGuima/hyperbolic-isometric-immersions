import HyperbolicPlane.Seed
noncomputable section
namespace HyperbolicPlane.Profiles

private theorem exp_width (n : ℕ) :
    Real.exp (8*((n:ℝ)*width)) = (2:ℝ)^n := by
  rw [show 8*((n:ℝ)*width) = n * Real.log 2 by unfold width; ring,
    Real.exp_nat_mul, Real.exp_log (by norm_num : 0 < (2:ℝ))]

private theorem end_cell_frequency {t : ℝ} (n : ℕ)
    (hl : ((n:ℝ)+1)*width ≤ |t|) (hr : |t| ≤ ((n:ℝ)+2)*width) :
    (2:ℝ)^n ≤ Real.exp (8*|t|) ∧ Real.exp (8*|t|) ≤ 4 * (2:ℝ)^n := by
  constructor
  · rw [← exp_width]
    apply Real.exp_le_exp.mpr
    nlinarith [width_pos]
  · calc
      _ ≤ Real.exp (8*(((n+2:ℕ):ℝ)*width)) := by
        apply Real.exp_le_exp.mpr
        push_cast
        linarith
      _ = _ := by rw [exp_width, pow_add]; ring

theorem cell_frequency_exp (cell : Cell) (t : ℝ) (ht : belongs cell t) :
    (multiplier cell : ℝ) ≤ Real.exp (8*|t|) ∧ Real.exp (8*|t|) ≤ 4 * multiplier cell := by
  cases cell with
  | center =>
    constructor
    · simp [multiplier, Real.one_le_exp_iff]
    · have h := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht (by norm_num : (0:ℝ) ≤ 8))
      have h₁ := exp_width 1
      norm_num at h₁
      simp only [multiplier, Nat.cast_one, mul_one]
      linarith
  | positive n =>
    obtain ⟨hl,hr⟩ := ht
    have ht₀ : 0 ≤ t := le_trans (mul_nonneg (by positivity) width_pos.le : 0 ≤ ((n:ℝ)+1)*width) hl
    simpa [multiplier, abs_of_nonneg ht₀] using
      end_cell_frequency (t := t) n (by rwa [abs_of_nonneg ht₀]) (by rwa [abs_of_nonneg ht₀])
  | negative n =>
    obtain ⟨hl,hr⟩ := ht
    have ht₀ : t ≤ 0 := by
      have h : 0 ≤ ((n:ℝ)+1)*width := mul_nonneg (by positivity) width_pos.le
      linarith
    simpa [multiplier, abs_of_nonpos ht₀] using
      end_cell_frequency (t := t) n (by rwa [abs_of_nonpos ht₀]) (by rwa [abs_of_nonpos ht₀])

/-- Explicit uniform comparison d ≍ cosh(t)^8 from §3.1, valid at shared endpoints. -/
theorem cell_frequency_bounds (cell : Cell) (t : ℝ) (ht : belongs cell t) :
    Real.cosh t^8 ≤ 4 * multiplier cell ∧ (multiplier cell : ℝ) ≤ 256 * Real.cosh t^8 := by
  obtain ⟨hl,hr⟩ := cell_frequency_exp cell t ht
  have he : Real.exp (8*|t|) = (Real.exp |t|)^8 := Real.exp_nat_mul |t| 8
  rw [he] at hl hr
  have hcos := Real.cosh_eq (|t|)
  rw [Real.cosh_abs] at hcos
  have h₁ : Real.cosh t ≤ Real.exp |t| := by
    have hh := Real.exp_le_exp.mpr (show -|t| ≤ |t| by linarith [abs_nonneg t])
    linarith
  have h₂ : Real.exp |t| ≤ 2 * Real.cosh t := by linarith [Real.exp_pos (-|t|)]
  constructor
  · exact (pow_le_pow_left₀ (Real.cosh_pos t).le h₁ 8).trans hr
  · exact hl.trans (by convert pow_le_pow_left₀ (Real.exp_pos |t|).le h₂ 8 using 1; ring)

end HyperbolicPlane.Profiles
