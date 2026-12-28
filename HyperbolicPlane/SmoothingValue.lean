import HyperbolicPlane.WeightedTaylor

/-! The absolute integral estimate on the outer polydisk for (6.6). -/
noncomputable section
open Metric Set Complex MeasureTheory
namespace HyperbolicPlane.Gaussian

private theorem absorb_scale (n m : ℕ) {A k : ℝ} (hA : 1 ≤ A) (hk : 0 ≤ k) (p u : Plane) :
    let v := A • (p-u)
    tailWeight n 0 v * (Real.exp (k*‖u-p‖) * ‖u-p‖^m) ≤
      A⁻¹^m * tailWeight (n+m) k v := by
  intro v
  have hp : 0 < A := zero_lt_one.trans_le hA
  have hv : ‖v‖ = A*‖u-p‖ := by
    dsimp only [v]; rw [norm_smul,Real.norm_eq_abs,abs_of_pos hp,norm_sub_rev]
  have hle : ‖u-p‖ ≤ ‖v‖ := by rw [hv]; exact le_mul_of_one_le_left (norm_nonneg _) hA
  have e₁ := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hle hk)
  have e₂ : ‖u-p‖^m ≤ A⁻¹^m * (1+‖v‖)^m := by
    rw [← mul_pow]
    apply pow_le_pow_left₀ (norm_nonneg _)
    rw [hv,mul_add,inv_mul_cancel_left₀ hp.ne']
    linarith [inv_pos.mpr hp]
  have he := mul_le_mul e₁ e₂ (pow_nonneg (norm_nonneg _) _) (Real.exp_pos _).le
  apply (mul_le_mul_of_nonneg_left he (show 0 ≤ tailWeight n 0 v by unfold tailWeight; positivity)).trans_eq
  simp [tailWeight,pow_add]; ring

/-- Subtract any reproduced polynomial whose real remainder obeys a weighted
Taylor bound, and rescale both Lebesgue coordinates by the real inverse width.
The factor A² from the kernel cancels exactly with the Jacobian. -/
theorem smoothing_value_bound {N b n m : ℕ} {H T : Bivariate} {F : Plane → ℝ}
    {p : Plane} {z : ℂ × ℂ} {A C B k : ℝ} (hA : 1 ≤ A) (hC : 0 ≤ C) (hB : 0 ≤ B) (hk : 0 ≤ k)
    (hker : ∀ u, ‖smoothingKernel N b H z u‖ ≤ C*A^2 * tailWeight n 0 (A • (p-u)))
    (hrem : ∀ u, ‖F u-atPoint T u‖ ≤ B * Real.exp (k*‖u-p‖) * ‖u-p‖^m)
    (hF : Integrable (fun u => smoothingKernel N b H z u * F u))
    (hT : Integrable (fun u => smoothingKernel N b H z u * atPoint T u))
    (hrep : gaussianSmoothing N b H (atPoint T) z = atComplexPoint T z) :
    ‖gaussianSmoothing N b H F z - atComplexPoint T z‖ ≤
      (C * (∫ v, tailWeight (n+m) k v)) * B * A⁻¹^m := by
  let M := C*A^2 * B * A⁻¹^m
  have hp : 0 < A := zero_lt_one.trans_le hA
  let T' := tailWeight (n+m) k
  have hint : Integrable (fun u => M * T' (A • (p-u))) :=
    (((tailWeight_integrable (n+m) k).comp_smul hp.ne').comp_sub_left p).const_mul M
  rw [← hrep,gaussianSmoothing,gaussianSmoothing,← integral_sub hF hT]
  apply (norm_integral_le_of_norm_le hint (Filter.Eventually.of_forall (fun u => ?_))).trans_eq
  · rw [integral_const_mul,integral_sub_left_eq_self (fun v : Plane => T' (A • v)) volume p,
        Measure.integral_comp_smul_of_nonneg volume T' A (hR := hp.le)]
    simp [M,T',Module.finrank_prod]; field_simp
  · rw [← mul_sub,← Complex.ofReal_sub,norm_mul,Complex.norm_real]
    have hb := mul_le_mul (hker u) (hrem u) (norm_nonneg _) (by unfold tailWeight; positivity)
    apply hb.trans
    let v := A • (p-u)
    have h := mul_le_mul_of_nonneg_left (absorb_scale n m hA hk p u) (show 0 ≤ C*A^2*B by positivity)
    dsimp only [M,T']
    convert h using 1 <;> ring

theorem frequency_disk_radius (b : ℕ) (hb : 1 ≤ b) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N ≥ N₀, ∀ p : Plane,
      let A := weight N p.1 ^ b
      1 ≤ A ∧ 4/A < ρ := by
  obtain ⟨n,hn⟩ := exists_nat_gt (4/ρ)
  refine ⟨max 1 n,le_max_left ..,fun N hN p => ?_⟩
  have h₁ : 1 ≤ N := (le_max_left ..).trans hN
  have hw : (N:ℝ) ≤ weight N p.1 :=
    le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ (by linarith [Real.cosh_pos p.1] : 1 ≤ 2+Real.cosh p.1))
  have hw₁ : 1 ≤ weight N p.1 := (by exact_mod_cast h₁ : (1:ℝ) ≤ N).trans hw
  have hA : weight N p.1 ≤ weight N p.1 ^ b := by simpa using pow_le_pow_right₀ hw₁ hb
  refine ⟨hw₁.trans hA,(div_lt_iff₀ (zero_lt_one.trans_le (hw₁.trans hA))).mpr ?_⟩
  have hle : (n:ℝ) ≤ N := by exact_mod_cast (le_max_right 1 n).trans hN
  have ht := (div_lt_iff₀ hρ).mp hn
  nlinarith [mul_le_mul_of_nonneg_right (hle.trans (hw.trans hA)) hρ.le]

end HyperbolicPlane.Gaussian
