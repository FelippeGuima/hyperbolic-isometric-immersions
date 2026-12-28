import HyperbolicPlane.Gaussian

/-! The variable Gaussian scale on a complex neighborhood of the real plane in §6.
Normalizing at a real center makes the estimates uniform even at either end. -/
noncomputable section
open Complex Real Filter
open scoped Topology
namespace HyperbolicPlane.Gaussian

def inverseKernelScale (N b : ℕ) (z : ℂ) := ((N : ℂ) * (2 + Complex.cosh z)^8)^b

private def scaleRatio (t : ℝ) (u : ℂ) := (2 + Complex.cosh ((t : ℂ)+u)) / (2+(Real.cosh t:ℂ))

private theorem scaleRatio_bound (t : ℝ) (u : ℂ) :
    ‖scaleRatio t u-1‖ ≤ ‖Complex.cosh u-1‖ + ‖Complex.sinh u‖ := by
  let a := Real.cosh t / (2 + Real.cosh t)
  let b := Real.sinh t / (2 + Real.cosh t)
  have hd : 0 < 2 + Real.cosh t := by positivity
  have ha : |a| ≤ 1 := by dsimp [a]; rw [abs_of_pos (div_pos (Real.cosh_pos _) hd),div_le_one hd]; linarith
  have hb : |b| ≤ 1 := by
    rw [show b = _ from (rfl : b = Real.sinh t / (2 + Real.cosh t)),abs_div,abs_of_pos hd,div_le_one hd,abs_le]
    have hr := Real.sinh_lt_cosh t
    have hl := Real.sinh_lt_cosh (-t)
    rw [Real.sinh_neg,Real.cosh_neg] at hl
    constructor <;> linarith
  have hc : (2+(Real.cosh t:ℂ)) ≠ 0 := by exact_mod_cast hd.ne'
  have he : scaleRatio t u-1 = (a:ℂ)*(Complex.cosh u-1) + (b:ℂ)*Complex.sinh u := by
    simp only [scaleRatio, Complex.cosh_add, ← Complex.ofReal_cosh, ← Complex.ofReal_sinh, a,b,
      Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_ofNat]
    field_simp [hc]
    <;> ring
  rw [he]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_) <;> rw [norm_mul, Complex.norm_real,Real.norm_eq_abs]
  · exact mul_le_of_le_one_left (norm_nonneg _) ha
  · exact mul_le_of_le_one_left (norm_nonneg _) hb

/-- For every exponent the normalized inverse width is arbitrarily close to one
on a uniform complex neighborhood of *every* real center. -/
theorem normalized_scale_close_uniform (b : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ > (0:ℝ), ∀ (N : ℕ), 0 < N → ∀ (t : ℝ) (u : ℂ), ‖u‖ < ρ →
    ‖inverseKernelScale N b ((t : ℂ)+u) / ((weight N t ^ b : ℝ) : ℂ) - 1‖ < ε := by
  have hp : ContinuousAt (fun z : ℂ => z^(8*b)) 1 := by fun_prop
  obtain ⟨η,hη,Hη⟩ := Metric.continuousAt_iff.mp hp ε hε
  have h : ContinuousAt (fun u : ℂ => ‖Complex.cosh u-1‖ + ‖Complex.sinh u‖) 0 := by fun_prop
  obtain ⟨ρ,hρ,Hρ⟩ := Metric.continuousAt_iff.mp h η hη
  refine ⟨ρ,hρ,fun N hN t u hu => ?_⟩
  have hu' : ‖Complex.cosh u-1‖ + ‖Complex.sinh u‖ < η := by
    simpa [Real.dist_eq,abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
      using Hρ (x := u) (by simpa using hu)
  have hr : dist (scaleRatio t u) 1 < η := (scaleRatio_bound t u).trans_lt hu'
  have hn : (N:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have d : 2+(Real.cosh t : ℂ) ≠ 0 := by exact_mod_cast (by positivity : 0 < 2+Real.cosh t).ne'
  have id : inverseKernelScale N b ((t:ℂ)+u) / ((weight N t ^ b : ℝ) : ℂ) = (scaleRatio t u)^(8*b) := by
    simp only [inverseKernelScale,weight,Complex.ofReal_pow,Complex.ofReal_mul,Complex.ofReal_natCast,
      Complex.ofReal_add,Complex.ofReal_ofNat,scaleRatio,pow_mul,← div_pow]
    rw [mul_div_mul_left _ _ hn]
    simp only [div_pow]
  rw [id]
  simpa [dist_eq_norm] using Hη hr

theorem normalized_scale_close (N b : ℕ) (hN : 0 < N) {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ > (0:ℝ), ∀ (t : ℝ) (u : ℂ), ‖u‖ < ρ →
    ‖inverseKernelScale N b ((t : ℂ)+u) / ((weight N t ^ b : ℝ) : ℂ) - 1‖ < ε := by
  obtain ⟨ρ, hρ, h⟩ := normalized_scale_close_uniform b hε
  exact ⟨ρ, hρ, h N hN⟩

/-- The real part of the square controls the real Gaussian decay even when the
scale acquires a small complex phase. -/
theorem normalized_scale_sector {a : ℂ} (h : ‖a-1‖ ≤ 1/8) :
    1/2 ≤ (a^2).re ∧ ‖a‖ ≤ 2 := by
  have hnorm : ‖a‖ ≤ 1/8+1 := by
    have hh := (norm_sub_norm_le a 1).trans h
    rw [norm_one] at hh
    linarith
  have hplus : ‖a+1‖ ≤ (1/8+1)+1 := by simpa using (norm_add_le a 1).trans (add_le_add_right hnorm ‖(1:ℂ)‖)
  have hs : ‖a^2-1‖ ≤ (1/8)*((1/8+1)+1) := by
    rw [show a^2-1 = (a-1)*(a+1) by ring,norm_mul]
    exact mul_le_mul h hplus (norm_nonneg _) (by norm_num)
  have hreal := (Complex.abs_re_le_norm (a^2-1)).trans hs
  simp only [Complex.sub_re,Complex.one_re,abs_le] at hreal
  exact ⟨by linarith [hreal.1],by linarith⟩

end HyperbolicPlane.Gaussian
