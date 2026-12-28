import HyperbolicPlane.TubePosition
import HyperbolicPlane.TubeSlowBounds

/-! Bounds on the first oscillation and the remainder in (4.3), in physical coordinates. -/
noncomputable section
open scoped ContDiff
namespace HyperbolicPlane

theorem plane_operator_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : Plane →L[ℝ] E) : ‖A‖ ≤ ‖A (1,0)‖ + ‖A (0,1)‖ := by
  apply A.opNorm_le_bound (by positivity)
  intro v
  have hv : v = v.1 • ((1,0) : Plane) + v.2 • ((0,1) : Plane) := by ext <;> simp
  calc
    ‖A v‖ = ‖v.1 • A (1,0) + v.2 • A (0,1)‖ := by conv_lhs => rw [hv,map_add,map_smul,map_smul]
    _ ≤ ‖v.1‖ * ‖A (1,0)‖ + ‖v.2‖ * ‖A (0,1)‖ := by simpa only [norm_smul] using norm_add_le (v.1 • A (1,0)) (v.2 • A (0,1))
    _ ≤ _ := by rw [add_mul]; nlinarith only [mul_le_mul_of_nonneg_right (norm_fst_le v) (norm_nonneg (A (1,0))),
                                            mul_le_mul_of_nonneg_right (norm_snd_le v) (norm_nonneg (A (0,1)))]

namespace Profiles
open CollarRecursion

def firstWave (g : Geometry) (N : ℕ) := oscillationTail g 1 N 1

theorem firstWave_eq (g : Geometry) (L N : ℕ) (p : Plane) :
    firstWave g N p = (gluedTerm g L N 1 p).2 := by
  simp [firstWave,oscillationTail,gluedTerm,termAt,coeff_U_one]

theorem oscillationTail_smooth (g : Geometry) (hg : Admissible g.seed g.speed g.c g.E) (L N m : ℕ) :
    ContDiff ℝ ∞ (oscillationTail g L N m) :=
  ContDiff.sum (fun i _ => (gluedTerm_smooth g hg L N i).snd)

private theorem actual_growth (g : Geometry) (hg : Admissible g.seed g.speed g.c g.E) (L : ℕ) :
    CoefficientGrowth g L := coefficientGrowth_of_leading g hg
      (leadingGrowth_of_frame g hg (parallel_frame_growth g.seed hg.2.1 hg.2.2.2.1)) L

/-- The first profile is the same at every truncation. Its size is small on the tube
scale and its physical derivative grows at most as cosh t, uniformly before L is chosen. -/
theorem firstWave_bounds (g : Geometry) (hg : Admissible g.seed g.speed g.c g.E) :
    ∃ K > (0:ℝ), ∀ N ≥ 1, ∀ p : Plane, ‖firstWave g N p‖ ≤ K/N/Real.cosh p.1 ∧
      ‖fderiv ℝ (firstWave g N) p‖ ≤ K*Real.cosh p.1 := by
  have h := oscillationTail_decay g hg 1 (actual_growth g hg 1) 1 (by decide)
  obtain ⟨A,hA,ha⟩ := h 0 0
  obtain ⟨B,hB,hb⟩ := h 1 0
  obtain ⟨C,hC,hc⟩ := h 0 1
  refine ⟨A+B+C,by positivity,fun N hN p => ?_⟩
  let a := Real.cosh p.1
  have h₁ : (1:ℝ) ≤ N := by exact_mod_cast hN
  have h₂ : 1 ≤ a := Real.one_le_cosh _
  have hn : (0:ℝ) < N := zero_lt_one.trans_le h₁
  have hap : 0 < a := Real.cosh_pos _
  have hv := ha N hN p
  have ht := hb N hN p
  have hx := hc N hN p
  change ‖firstWave g N p‖ ≤ A*(N:ℝ)^(-1:ℤ)*a^(-7:ℤ) at hv
  change ‖fderiv ℝ (firstWave g N) p (1,0)‖ ≤ B*(N:ℝ)^(-1:ℤ)*a^(-7:ℤ) at ht
  change ‖fderiv ℝ (firstWave g N) p (0,1)‖ ≤ C*(N:ℝ)^(0:ℤ)*a^(1:ℤ) at hx
  simp only [zpow_zero,mul_one,zpow_one] at hx
  have hw := zpow_le_zpow_right₀ h₂ (show (-7:ℤ) ≤ -1 by decide)
  have hw' := zpow_le_zpow_right₀ h₂ (show (-7:ℤ) ≤ 0 by decide)
  rw [zpow_neg_one] at hw hv ht
  rw [zpow_zero] at hw'
  constructor
  · change _ ≤ (A+B+C)/N/a
    rw [div_eq_mul_inv,div_eq_mul_inv]
    exact hv.trans (mul_le_mul (mul_le_mul_of_nonneg_right (by linarith) (inv_nonneg.mpr hn.le)) hw
      (zpow_nonneg hap.le _) (by positivity))
  · apply (plane_operator_bound _).trans
    have htb : B*(N:ℝ)⁻¹*a^(-7:ℤ) ≤ B := by
      simpa using mul_le_mul (mul_le_of_le_one_right hB.le (inv_le_one_of_one_le₀ h₁)) hw'
        (zpow_nonneg hap.le _) hB.le
    nlinarith only [ht.trans htb,hx,mul_le_mul_of_nonneg_left h₂ hB.le,mul_nonneg hA.le hap.le]

/-- The value and both physical first derivatives of the higher oscillations are
uniformly small with the perturbation weight, after the truncation is fixed. -/
theorem higherWave_bounds (g : Geometry) (hg : Admissible g.seed g.speed g.c g.E) (L : ℕ) :
    ∃ K > (0:ℝ), ∀ N ≥ 1, ∀ p : Plane,
      ‖oscillationTail g L N 2 p‖ + ‖fderiv ℝ (oscillationTail g L N 2) p‖ ≤ K/N/Real.cosh p.1^2 := by
  have h := oscillationTail_decay g hg L (actual_growth g hg L) 2 (by decide)
  obtain ⟨A,hA,ha⟩ := h 0 0
  obtain ⟨B,hB,hb⟩ := h 1 0
  obtain ⟨C,hC,hc⟩ := h 0 1
  refine ⟨A+B+C,by positivity,fun N hN p => ?_⟩
  let a := Real.cosh p.1
  have h₁ : (1:ℝ) ≤ N := by exact_mod_cast hN
  have h₂ : 1 ≤ a := Real.one_le_cosh _
  have hn : (0:ℝ) < N := zero_lt_one.trans_le h₁
  have hap : 0 < a := Real.cosh_pos _
  have aux (D : ℝ) (hD : 0 ≤ D) (i j : ℤ) (hi : i ≤ -1) (hj : j ≤ -2) :
      D*(N:ℝ)^i*a^j ≤ D/N/a^2 := by
    have hni := zpow_le_zpow_right₀ h₁ hi
    have haj := zpow_le_zpow_right₀ h₂ hj
    rw [zpow_neg_one] at hni
    rw [show (-2:ℤ) = -(2:ℕ) by decide,zpow_neg,zpow_natCast] at haj
    simpa only [div_eq_mul_inv] using mul_le_mul (mul_le_mul_of_nonneg_left hni hD) haj
      (zpow_nonneg hap.le _) (mul_nonneg hD (inv_nonneg.mpr hn.le))
  have hv := ha N hN p
  have ht := hb N hN p
  have hx := hc N hN p
  let F := oscillationTail g L N 2
  change ‖F p‖ ≤ A*(N:ℝ)^(-2:ℤ)*a^(-12:ℤ) at hv
  change ‖fderiv ℝ F p (1,0)‖ ≤ B*(N:ℝ)^(-2:ℤ)*a^(-12:ℤ) at ht
  change ‖fderiv ℝ F p (0,1)‖ ≤ C*(N:ℝ)^(-1:ℤ)*a^(-4:ℤ) at hx
  have he := add_le_add (hv.trans (aux _ hA.le _ _ (by decide) (by decide)))
    ((plane_operator_bound (fderiv ℝ F p)).trans (add_le_add (ht.trans (aux _ hB.le _ _ (by decide) (by decide)))
      (hx.trans (aux _ hC.le _ _ (by decide) (by decide)))))
  change _ ≤ (A+B+C)/N/a^2
  exact he.trans_eq (by ring)

end Profiles
end HyperbolicPlane
