import HyperbolicSpace.Scale

/-! The flat cutoff used in relative metric correction. Its derivatives
satisfy a single quadratic exponential bound for all translations and all
radial slopes of absolute value at most one. -/

noncomputable section
open scoped ContDiff

namespace HyperbolicSpace.Annulus

private def flatPower (k : ℕ) (x : ℝ) : ℝ :=
  x⁻¹ ^ k * expNegInvGlue x

open Polynomial in
private theorem flatPower_smooth (k : ℕ) : ContDiff ℝ ∞ (flatPower k) := by
  have h := expNegInvGlue.contDiff_polynomial_eval_inv_mul (n := ⊤) (X ^ k)
  simp only [eval_pow, eval_X] at h
  exact h

open Polynomial in
private theorem flatPower_deriv (k : ℕ) (x : ℝ) :
    HasDerivAt (flatPower k) (flatPower (k + 2) x - k * flatPower (k + 1) x) x := by
  have hd := expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul (X ^ k) x
  simp only [derivative_X_pow, eval_mul, eval_sub, eval_pow, eval_C, eval_X] at hd
  unfold flatPower
  convert hd using 1
  cases k with
  | zero => simp
  | succ k =>
    simp only [Nat.add_sub_cancel, pow_succ]
    ring

private theorem flatPower_le (k : ℕ) (x : ℝ) :
    |flatPower k x| ≤ Real.exp ((k : ℝ) ^ 2) := by
  rcases le_or_gt x 0 with hx | hx
  · simpa [flatPower, expNegInvGlue.zero_of_nonpos hx] using
      (Real.exp_pos ((k : ℝ) ^ 2)).le
  have hk : (0 : ℝ) < k.factorial := by positivity
  have he := (div_le_iff₀ hk).mp
    (Real.pow_div_factorial_le_exp x⁻¹ (inv_nonneg.mpr hx.le) k)
  calc
    |flatPower k x| = x⁻¹ ^ k / Real.exp x⁻¹ := by
      simp only [flatPower, expNegInvGlue, if_neg hx.not_ge, Real.exp_neg, ← div_eq_mul_inv]
      exact abs_of_nonneg (by positivity)
    _ ≤ (k.factorial : ℝ) := (div_le_iff₀ (Real.exp_pos _)).mpr (by rwa [mul_comm])
    _ ≤ (k : ℝ) ^ k := by exact_mod_cast k.factorial_le_pow
    _ ≤ Real.exp (k : ℝ) ^ k :=
      pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (k : ℝ)]) k
    _ = Real.exp ((k : ℝ) ^ 2) := by rw [← Real.exp_nat_mul, pow_two]

private def radialPower (k : ℕ) (a b : ℝ) : Scalar :=
  fun p => flatPower k (a * p.1 + b)

private theorem radialPower_smooth (k : ℕ) (a b : ℝ) :
    ContDiff ℝ ∞ (radialPower k a b) :=
  (flatPower_smooth k).comp ((contDiff_const.mul contDiff_fst).add contDiff_const)

private theorem radialPower_diff (k : ℕ) (a b : ℝ) (i : Bool) :
    diff i (radialPower k a b) =
      (a * (dir i).1) • (radialPower (k + 2) a b + (-(k : ℝ)) • radialPower (k + 1) a b) := by
  funext p
  have ha : HasFDerivAt (fun q : Plane => a * q.1 + b)
      (a • ContinuousLinearMap.fst ℝ ℝ ℝ) p := (hasFDerivAt_fst.const_mul a).add_const b
  have hd := (flatPower_deriv k _).comp_hasFDerivAt p ha
  change fderiv ℝ (flatPower k ∘ fun q : Plane => a * q.1 + b) p (dir i) = _
  rw [hd.fderiv]
  have hfst : ContinuousLinearMap.fst ℝ ℝ ℝ (dir i) = (dir i).1 := rfl
  simp only [ContinuousLinearMap.smul_apply, smul_eq_mul, hfst,
    Pi.smul_apply, Pi.add_apply, radialPower]
  ring

private theorem pd_scalar_multiple {f : Scalar} (hf : ContDiff ℝ ∞ f)
    (d : ℝ) (l : List Bool) : pd l (d • f) = d • pd l f := by
  induction l generalizing f with
  | nil => rfl
  | cons i l ih =>
    have hs : diff i (d • f) = d • diff i f := by
      funext p
      unfold diff
      rw [((hf.differentiable (by simp) p).hasFDerivAt.const_smul d).fderiv]
      rfl
    rw [pd_cons, hs, ih (diff_smooth hf i), pd_cons]


/-- Increasing the exponent index by at most two leaves room for the
coefficient k + 1 when the order of differentiation increases by one. -/
private theorem radialPower_step (k n : ℕ) :
    Real.exp (((k : ℝ) + 2 + 3 * n) ^ 2) +
      k * Real.exp (((k : ℝ) + 1 + 3 * n) ^ 2) ≤
    Real.exp (((k : ℝ) + 3 * (n + 1 : ℝ)) ^ 2) := by
  have hle : Real.exp (((k : ℝ) + 1 + 3 * n) ^ 2) ≤
      Real.exp (((k : ℝ) + 2 + 3 * n) ^ 2) := by
    apply Real.exp_monotone
    gcongr
    linarith
  calc
    _ ≤ ((k : ℝ) + 1) * Real.exp (((k : ℝ) + 2 + 3 * n) ^ 2) := by
      rw [add_mul, one_mul, add_comm ((k : ℝ) * _)]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg _))
    _ ≤ Real.exp k * Real.exp (((k : ℝ) + 2 + 3 * n) ^ 2) :=
      mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) (Real.exp_pos _).le
    _ ≤ _ := by
      rw [← Real.exp_add, Real.exp_le_exp]
      nlinarith [Nat.cast_nonneg (α := ℝ) k, Nat.cast_nonneg (α := ℝ) n]

private theorem radialPower_bound (k : ℕ) (a b : ℝ) (ha : |a| ≤ 1)
    (l : List Bool) (p : Plane) :
    |pd l (radialPower k a b) p| ≤ Real.exp (((k : ℝ) + 3 * l.length) ^ 2) := by
  induction l generalizing k with
  | nil => simpa [radialPower] using flatPower_le k (a * p.1 + b)
  | cons i l ih =>
    have hi : |a * (dir i).1| ≤ 1 := by cases i <;> simp [dir, ha]
    have h1 := radialPower_smooth (k + 1) a b
    have h2 := radialPower_smooth (k + 2) a b
    have h3 : ContDiff ℝ ∞ (-(k : ℝ) • radialPower (k + 1) a b) := h1.const_smul (-(k : ℝ))
    have h4 : ContDiff ℝ ∞ (radialPower (k + 2) a b + -(k : ℝ) • radialPower (k + 1) a b) :=
      h2.add h3
    rw [pd_cons, radialPower_diff, pd_scalar_multiple h4,
      pd_add h2 h3, pd_scalar_multiple h1, Pi.smul_apply, smul_eq_mul, abs_mul]
    refine (mul_le_of_le_one_left (abs_nonneg _) hi).trans ?_
    rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_neg, Nat.abs_cast, List.length_cons, Nat.cast_add, Nat.cast_one]
    apply le_trans _ (radialPower_step k l.length)
    exact add_le_add (by simpa using ih (k + 2))
      (mul_le_mul_of_nonneg_left (by simpa using ih (k + 1)) (Nat.cast_nonneg _))

/-- Uniform control of the basic flat cutoff in the radial coordinate. -/
theorem control_expNegInvGlue (a b : ℝ) (ha : |a| ≤ 1) :
    Control 9 1 (fun p => expNegInvGlue (a * p.1 + b)) := by
  have he : (fun p : Plane => expNegInvGlue (a * p.1 + b)) = radialPower 0 a b := by
    funext p
    simp [radialPower, flatPower]
  rw [he]
  refine ⟨zero_le_one, radialPower_smooth _ _ _, fun l p => ?_⟩
  simpa [wt, mul_pow, show (3 : ℝ) ^ 2 = 9 by norm_num] using radialPower_bound 0 a b ha l p

theorem exists_control_expNegInvGlue :
    ∃ A C : ℝ, 0 ≤ A ∧ ∀ a b : ℝ, |a| ≤ 1 →
      Control A C (fun p => expNegInvGlue (a * p.1 + b)) :=
  ⟨9, 1, by norm_num, control_expNegInvGlue⟩

end HyperbolicSpace.Annulus
