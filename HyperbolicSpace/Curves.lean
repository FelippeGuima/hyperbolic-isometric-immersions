import HyperbolicSpace.Definitions
import Mathlib

/- The shared definitions for this module are in HyperbolicSpace.Definitions. -/

/-!
Section 9. The angular curves, their tangents and accelerations.
The Euclidean scalar product is `dotProduct` on the three real components.
The formulas and the curvature bound hold for every real parameter.
-/

noncomputable section
open scoped ContDiff Real

namespace HyperbolicSpace.Ribbon

/-- Reflection in the real axis of the complex plane, fixing the third axis. -/
def reflect (v : V3) : V3 := ![v 0, -v 1, v 2]

theorem contDiff_gamma : ContDiff ℝ ∞ (fun x : ℝ × ℝ => gamma x.1 x.2) := by
  apply contDiff_pi.mpr
  intro i
  fin_cases i <;> simp [gamma] <;> fun_prop

theorem contDiff_tangent : ContDiff ℝ ∞ (fun x : ℝ × ℝ => tangent x.1 x.2) := by
  apply contDiff_pi.mpr
  intro i
  fin_cases i <;> simp [tangent] <;> fun_prop

theorem contDiff_accel : ContDiff ℝ ∞ (fun x : ℝ × ℝ => accel x.1 x.2) := by
  apply contDiff_pi.mpr
  intro i
  fin_cases i <;> simp [accel] <;> fun_prop

theorem hasDerivAt_gamma (l t : ℝ) : HasDerivAt (gamma l) (tangent l t) t := by
  have h₂ := (hasDerivAt_id' t).const_mul 2
  have h₃ := (hasDerivAt_id' t).const_mul 3
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i <;> simp [gamma, tangent]
  · convert ((Real.hasDerivAt_cos t).const_mul (Real.cos l ^ 2)).sub
      (h₃.cos.const_mul (Real.sin l ^ 2 / 3)) using 1
    ring
  · convert ((Real.hasDerivAt_sin t).const_mul (Real.cos l ^ 2)).add
      (h₃.sin.const_mul (Real.sin l ^ 2 / 3)) using 1
    ring
  · convert h₂.cos.const_mul (Real.cos l * Real.sin l) using 1
    ring

theorem hasDerivAt_tangent (l t : ℝ) : HasDerivAt (tangent l) (accel l t) t := by
  have h₂ := (hasDerivAt_id' t).const_mul 2
  have h₃ := (hasDerivAt_id' t).const_mul 3
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i <;> simp [tangent, accel, -neg_mul]
  · convert ((Real.hasDerivAt_sin t).const_mul (-(Real.cos l ^ 2))).add
      (h₃.sin.const_mul (Real.sin l ^ 2)) using 1
    ring
  · convert ((Real.hasDerivAt_cos t).const_mul (Real.cos l ^ 2)).add
      (h₃.cos.const_mul (Real.sin l ^ 2)) using 1
    ring
  · convert h₂.sin.const_mul (-2 * Real.cos l * Real.sin l) using 1
    ring

theorem deriv_gamma (l t : ℝ) : deriv (gamma l) t = tangent l t :=
  (hasDerivAt_gamma l t).deriv

theorem deriv_tangent (l t : ℝ) : deriv (tangent l) t = accel l t :=
  (hasDerivAt_tangent l t).deriv

/-- The horizontal cross term has frequency four, cancelled by the third coordinate. -/
theorem unit_speed (l t : ℝ) : tangent l t ⬝ᵥ tangent l t = 1 := by
  calc
    _ = Real.cos l ^ 4 + Real.sin l ^ 4 +
        2 * Real.cos l ^ 2 * Real.sin l ^ 2 * Real.cos (4 * t) +
        4 * Real.cos l ^ 2 * Real.sin l ^ 2 * Real.sin (2 * t) ^ 2 := by
      rw [show 4 * t = t + 3 * t by ring, Real.cos_add]
      simp [dotProduct, Fin.sum_univ_three, tangent]
      linear_combination Real.cos l ^ 4 * Real.sin_sq_add_cos_sq t +
        Real.sin l ^ 4 * Real.sin_sq_add_cos_sq (3 * t)
    _ = (Real.cos l ^ 2 + Real.sin l ^ 2) ^ 2 := by
      rw [show 4 * t = 2 * (2 * t) by ring, Real.cos_two_mul]
      linear_combination 4 * Real.cos l ^ 2 * Real.sin l ^ 2 * Real.sin_sq_add_cos_sq (2 * t)
    _ = 1 := by rw [Real.cos_sq_add_sin_sq, one_pow]

theorem accel_sq_expansion (l t : ℝ) :
    accel l t ⬝ᵥ accel l t =
      Real.cos l ^ 4 + 9 * Real.sin l ^ 4 -
        6 * Real.cos l ^ 2 * Real.sin l ^ 2 * Real.cos (4 * t) +
        16 * Real.cos l ^ 2 * Real.sin l ^ 2 * Real.cos (2 * t) ^ 2 := by
  rw [show 4 * t = t + 3 * t by ring, Real.cos_add]
  simp [dotProduct, Fin.sum_univ_three, accel]
  linear_combination Real.cos l ^ 4 * Real.cos_sq_add_sin_sq t +
    9 * Real.sin l ^ 4 * Real.cos_sq_add_sin_sq (3 * t)

/-- A sum of nonnegative terms gives the bound of §9 directly in coordinates. -/
theorem accel_sq (l t : ℝ) :
    accel l t ⬝ᵥ accel l t =
      1 + 8 * Real.sin l ^ 4 + 4 * Real.cos l ^ 2 * Real.sin l ^ 2 +
        4 * Real.cos l ^ 2 * Real.sin l ^ 2 * Real.cos (2 * t) ^ 2 := by
  rw [accel_sq_expansion, show 4 * t = 2 * (2 * t) by ring, Real.cos_two_mul]
  linear_combination (Real.cos l ^ 2 + Real.sin l ^ 2 + 1) * Real.cos_sq_add_sin_sq l

theorem one_le_accel_sq (l t : ℝ) : 1 ≤ accel l t ⬝ᵥ accel l t := by
  rw [accel_sq]
  exact le_add_of_le_of_nonneg
    (le_add_of_le_of_nonneg (le_add_of_nonneg_right (by positivity)) (by positivity))
    (by positivity)

theorem one_le_curvature (l t : ℝ) : 1 ≤ curvature l t :=
  Real.one_le_sqrt.mpr (one_le_accel_sq l t)

theorem curvature_pos (l t : ℝ) : 0 < curvature l t :=
  zero_lt_one.trans_le (one_le_curvature l t)

theorem curvature_sq (l t : ℝ) : curvature l t ^ 2 = accel l t ⬝ᵥ accel l t :=
  Real.sq_sqrt (zero_le_one.trans (one_le_accel_sq l t))

theorem contDiff_curvature : ContDiff ℝ ∞ (fun x : ℝ × ℝ => curvature x.1 x.2) := by
  apply ContDiff.sqrt
  · simp only [accel_sq]
    fun_prop
  · exact fun x => (zero_lt_one.trans_le (one_le_accel_sq x.1 x.2)).ne'

theorem tangent_dot_accel (l t : ℝ) : tangent l t ⬝ᵥ accel l t = 0 := by
  have hd := hasDerivAt_pi.mp (hasDerivAt_tangent l t)
  have hs : HasDerivAt (fun x => tangent l x ⬝ᵥ tangent l x)
      (accel l t ⬝ᵥ tangent l t + tangent l t ⬝ᵥ accel l t) t := by
    unfold dotProduct
    rw [← Finset.sum_add_distrib]
    exact HasDerivAt.fun_sum fun i _ => (hd i).mul (hd i)
  simp only [unit_speed, dotProduct_comm (accel l t)] at hs
  have he := hs.unique (hasDerivAt_const t (1 : ℝ))
  linarith

theorem gamma_periodic (l : ℝ) : Function.Periodic (gamma l) (2 * π) := by
  intro t
  have hc₂ : Real.cos (2 * t + 2 * (2 * π)) = Real.cos (2 * t) := by
    simpa using Real.cos_add_nat_mul_two_pi (2 * t) 2
  have hc₃ : Real.cos (3 * t + 3 * (2 * π)) = Real.cos (3 * t) := by
    simpa using Real.cos_add_nat_mul_two_pi (3 * t) 3
  have hs₃ : Real.sin (3 * t + 3 * (2 * π)) = Real.sin (3 * t) := by
    simpa using Real.sin_add_nat_mul_two_pi (3 * t) 3
  simp only [gamma, mul_add, Real.cos_add_two_pi, Real.sin_add_two_pi, hc₂, hc₃, hs₃]

theorem tangent_periodic (l : ℝ) : Function.Periodic (tangent l) (2 * π) := by
  intro t
  rw [← deriv_gamma, ← deriv_gamma, ← deriv_comp_add_const, funext (gamma_periodic l)]

theorem accel_periodic (l : ℝ) : Function.Periodic (accel l) (2 * π) := by
  intro t
  rw [← deriv_tangent, ← deriv_tangent, ← deriv_comp_add_const, funext (tangent_periodic l)]

theorem curvature_periodic (l : ℝ) : Function.Periodic (curvature l) (2 * π) := by
  intro t
  rw [curvature, accel_periodic l t, curvature]

/-- Each full turn has zero tangent integral, regardless of the starting angle. -/
theorem integral_tangent (l a : ℝ) : ∫ t in a..a + 2 * π, tangent l t = 0 := by
  have hc : Continuous (tangent l) :=
    continuous_iff_continuousAt.mpr fun t => (hasDerivAt_tangent l t).continuousAt
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => hasDerivAt_gamma l t) (hc.intervalIntegrable _ _), gamma_periodic l a, sub_self]

theorem gamma_neg (l t : ℝ) : gamma l (-t) = reflect (gamma l t) := by
  ext i
  fin_cases i <;> simp [gamma, reflect, add_comm]

theorem tangent_neg (l t : ℝ) : tangent l (-t) = -reflect (tangent l t) := by
  ext i
  fin_cases i <;> simp [tangent, reflect, add_comm]

theorem accel_neg (l t : ℝ) : accel l (-t) = reflect (accel l t) := by
  ext i
  fin_cases i <;> simp [accel, reflect, add_comm]

theorem curvature_neg (l t : ℝ) : curvature l (-t) = curvature l t := by
  simp [curvature, accel_sq]

/-- The initial circle has winding one. -/
theorem gamma_zero (t : ℝ) : gamma 0 t = ![Real.cos t, Real.sin t, 0] := by
  simp [gamma]

/-- The final circle has radius 1/3 and winding -3. -/
theorem gamma_pi_div_two (t : ℝ) :
    gamma (π / 2) t = ![-Real.cos (3 * t) / 3, Real.sin (3 * t) / 3, 0] := by
  ext i
  fin_cases i <;> simp [gamma] <;> ring

theorem tangent_zero (t : ℝ) : tangent 0 t = ![-Real.sin t, Real.cos t, 0] := by
  simp [tangent]

theorem tangent_pi_div_two (t : ℝ) :
    tangent (π / 2) t = ![Real.sin (3 * t), Real.cos (3 * t), 0] := by
  simp [tangent]

theorem accel_zero (t : ℝ) : accel 0 t = ![-Real.cos t, -Real.sin t, 0] := by
  simp [accel]

theorem accel_pi_div_two (t : ℝ) :
    accel (π / 2) t = ![3 * Real.cos (3 * t), -3 * Real.sin (3 * t), 0] := by
  simp [accel]

theorem curvature_zero (t : ℝ) : curvature 0 t = 1 := by
  simp [curvature, accel_sq]

theorem curvature_pi_div_two (t : ℝ) : curvature (π / 2) t = 3 := by
  norm_num [curvature, accel_sq]

/-- The coordinate derivative is precisely the rotating great-circle tangent
of §9. The first two entries express rotation by -t, fixing the third. -/
theorem tangent_rotating (l t : ℝ) :
    tangent l t =
      ![-Real.cos (2 * l) * Real.sin (2 * t) * Real.cos t + Real.cos (2 * t) * Real.sin t,
        Real.cos (2 * l) * Real.sin (2 * t) * Real.sin t + Real.cos (2 * t) * Real.cos t,
        -Real.sin (2 * l) * Real.sin (2 * t)] := by
  have hs : Real.sin t = Real.sin (2 * t) * Real.cos t - Real.cos (2 * t) * Real.sin t := by
    rw [← Real.sin_sub, show 2 * t - t = t by ring]
  have hc : Real.cos t = Real.cos (2 * t) * Real.cos t + Real.sin (2 * t) * Real.sin t := by
    rw [← Real.cos_sub, show 2 * t - t = t by ring]
  ext i
  fin_cases i <;> simp [tangent, show 3 * t = 2 * t + t by ring, Real.sin_add, Real.cos_add,
    Real.sin_two_mul l, Real.cos_two_mul' l]
  · linear_combination -(Real.cos l ^ 2) * hs +
      Real.cos (2 * t) * Real.sin t * Real.cos_sq_add_sin_sq l
  · linear_combination Real.cos l ^ 2 * hc +
      Real.cos (2 * t) * Real.cos t * Real.cos_sq_add_sin_sq l
  · left
    ring

end HyperbolicSpace.Ribbon
