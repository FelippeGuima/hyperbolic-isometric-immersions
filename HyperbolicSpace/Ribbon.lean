import HyperbolicSpace.Definitions
import HyperbolicSpace.Frenet
import HyperbolicSpace.LinearInverse

/- The shared definitions for this module are in HyperbolicSpace.Definitions. -/

/-!
Section 9. Flat references before the angular change of variables.
In the coordinates (u,η) the metric is du² + dΘ², where Θ = η + h p.
All four rows of the reference frame are computed in these same coordinates.
-/

noncomputable section
open scoped ContDiff Real Matrix
open HyperbolicSpace.Annulus

namespace HyperbolicSpace.Ribbon

theorem join4_dot (x y : V3) (s t : ℝ) :
    join4 x s ⬝ᵥ join4 y t = x ⬝ᵥ y + s * t := by
  simp [dotProduct, Fin.sum_univ_three, Fin.sum_univ_four, join4]

theorem smul_join4 (a : ℝ) (x : V3) (s : ℝ) :
    a • join4 x s = join4 (a • x) (a * s) := by
  ext i
  fin_cases i <;> rfl

theorem hasDerivAt_join4 {f : ℝ → V3} {g : ℝ → ℝ} {x : V3} {s t : ℝ}
    (hf : HasDerivAt f x t) (hg : HasDerivAt g s t) :
    HasDerivAt (fun u => join4 (f u) (g u)) (join4 x s) t := by
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i
  · exact hasDerivAt_pi.mp hf 0
  · exact hasDerivAt_pi.mp hf 1
  · exact hasDerivAt_pi.mp hf 2
  · exact hg

theorem contDiff_join4 {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → V3} {g : E → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (fun x => join4 (f x) (g x)) := by
  apply contDiff_pi.mpr
  intro i
  fin_cases i
  · exact contDiff_pi.mp hf 0
  · exact contDiff_pi.mp hf 1
  · exact contDiff_pi.mp hf 2
  · exact hg

section Partial
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : Plane → E}
    {p : Plane} {v : E}

theorem du_of_hasDerivAt (hf : ContDiff ℝ ∞ f)
    (hd : HasDerivAt (fun u => f (u, p.2)) v p.1) : du f p = v :=
  ((hf.differentiable (by simp) p).hasFDerivAt.comp_hasDerivAt p.1
    ((hasDerivAt_id' p.1).prodMk (hasDerivAt_const p.1 p.2))).unique hd

theorem da_of_hasDerivAt (hf : ContDiff ℝ ∞ f)
    (hd : HasDerivAt (fun t => f (p.1, t)) v p.2) : da f p = v :=
  ((hf.differentiable (by simp) p).hasFDerivAt.comp_hasDerivAt p.2
    ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id' p.2))).unique hd

end Partial

section Bending

def h₁ (δ u : ℝ) : ℝ := -Real.sin (u / δ)
def z₁ (δ u : ℝ) : ℝ := Real.cos (u / δ)
def h₂ (δ u : ℝ) : ℝ := -Real.cos (u / δ) / δ
def z₂ (δ u : ℝ) : ℝ := -Real.sin (u / δ) / δ

theorem contDiff_h (δ : ℝ) : ContDiff ℝ ∞ (h δ) := by unfold h; fun_prop
theorem contDiff_z (δ : ℝ) : ContDiff ℝ ∞ (z δ) := by unfold z; fun_prop

variable {δ : ℝ}

theorem hasDerivAt_h (hδ : 0 < δ) (u : ℝ) : HasDerivAt (h δ) (h₁ δ u) u := by
  convert ((hasDerivAt_id' u).div_const δ).cos.const_mul δ using 1
  unfold h₁
  field_simp

theorem hasDerivAt_z (hδ : 0 < δ) (u : ℝ) : HasDerivAt (z δ) (z₁ δ u) u := by
  convert ((hasDerivAt_id' u).div_const δ).sin.const_mul δ using 1
  unfold z₁
  field_simp

theorem hasDerivAt_h₁ (δ u : ℝ) : HasDerivAt (h₁ δ) (h₂ δ u) u := by
  convert ((hasDerivAt_id' u).div_const δ).sin.neg using 1
  simp [h₂, div_eq_mul_inv]

theorem hasDerivAt_z₁ (δ u : ℝ) : HasDerivAt (z₁ δ) (z₂ δ u) u := by
  convert ((hasDerivAt_id' u).div_const δ).cos using 1
  simp [z₂, div_eq_mul_inv]

theorem radial_speed (δ u : ℝ) : h₁ δ u ^ 2 + z₁ δ u ^ 2 = 1 := by
  simp [h₁, z₁, Real.sin_sq_add_cos_sq]

theorem radial_curvature (δ u : ℝ) :
    z₁ δ u * h₂ δ u - h₁ δ u * z₂ δ u = -(1 / δ) := by
  unfold z₁ h₁ z₂ h₂
  simp only [div_eq_mul_inv]
  linear_combination -δ⁻¹ * Real.cos_sq_add_sin_sq (u * δ⁻¹)

theorem h_bound (hδ : 0 < δ) (u : ℝ) : |h δ u| ≤ δ := by
  rw [h, abs_mul, abs_of_pos hδ]
  exact mul_le_of_le_one_right hδ.le (Real.abs_cos_le_one _)

end Bending

/-- Angular Jacobian D in the rectifying ribbon formula. -/
def jac (δ l : ℝ) (p : Plane) : ℝ := 1 + h δ p.1 * deriv (pitch l) p.2

/-- A single bending circle works over the entire closed parameter interval. -/
theorem exists_uniform_jac :
    ∃ δ : ℝ, 0 < δ ∧ ∀ l ∈ Set.Icc (0 : ℝ) (π / 2), ∀ p : Plane, 1 / 2 ≤ jac δ l p := by
  obtain ⟨δ, hδ, hbound⟩ := exists_uniform_radius
  exact ⟨δ, hδ, fun l hl p => hbound l hl p.2 (h δ p.1) (h_bound hδ p.1)⟩

theorem contDiff_theta (δ l : ℝ) : ContDiff ℝ ∞ (theta δ l) :=
  contDiff_snd.add (((contDiff_h δ).comp contDiff_fst).mul
    ((smooth_slice (f := pitch) contDiff_pitch l).comp contDiff_snd))

theorem contDiff_reference (δ l : ℝ) : ContDiff ℝ ∞ (reference δ l) :=
  contDiff_join4
    (((smooth_slice (f := gamma) contDiff_gamma l).comp contDiff_snd).add
      (((contDiff_h δ).comp contDiff_fst).smul
        ((smooth_slice (f := ruling) contDiff_ruling l).comp contDiff_snd)))
    ((contDiff_z δ).comp contDiff_fst)

section Derivatives
variable {δ : ℝ}

theorem du_theta (hδ : 0 < δ) (l : ℝ) (p : Plane) :
    du (theta δ l) p = h₁ δ p.1 * pitch l p.2 :=
  du_of_hasDerivAt (contDiff_theta δ l)
    (((hasDerivAt_h hδ p.1).mul_const (pitch l p.2)).const_add p.2)

theorem da_theta (δ l : ℝ) (p : Plane) : da (theta δ l) p = jac δ l p :=
  da_of_hasDerivAt (contDiff_theta δ l)
    ((hasDerivAt_id' p.2).add ((hasDerivAt_pitch l p.2).const_mul (h δ p.1)))

theorem du_reference (hδ : 0 < δ) (l : ℝ) (p : Plane) :
    du (reference δ l) p = join4 (h₁ δ p.1 • ruling l p.2) (z₁ δ p.1) :=
  du_of_hasDerivAt (contDiff_reference δ l)
    (hasDerivAt_join4
      (((hasDerivAt_h hδ p.1).smul_const (ruling l p.2)).const_add (gamma l p.2))
      (hasDerivAt_z hδ p.1))

theorem da_reference (δ l : ℝ) (p : Plane) :
    da (reference δ l) p = join4 (jac δ l p • tangent l p.2) 0 := by
  refine da_of_hasDerivAt (contDiff_reference δ l) ?_
  rw [jac, add_smul, one_smul, mul_smul]
  exact hasDerivAt_join4
    ((hasDerivAt_gamma l p.2).add ((hasDerivAt_ruling l p.2).const_smul (h δ p.1)))
    (hasDerivAt_const p.2 (z δ p.1))

theorem du_du_reference (hδ : 0 < δ) (l : ℝ) (p : Plane) :
    du (du (reference δ l)) p = join4 (h₂ δ p.1 • ruling l p.2) (z₂ δ p.1) := by
  refine du_of_hasDerivAt (du_smooth (contDiff_reference δ l)) ?_
  simp only [du_reference hδ]
  exact hasDerivAt_join4 ((hasDerivAt_h₁ δ p.1).smul_const (ruling l p.2))
    (hasDerivAt_z₁ δ p.1)

theorem du_da_reference (hδ : 0 < δ) (l : ℝ) (p : Plane) :
    du (da (reference δ l)) p =
      join4 ((h₁ δ p.1 * deriv (pitch l) p.2) • tangent l p.2) 0 := by
  refine du_of_hasDerivAt (da_smooth (contDiff_reference δ l)) ?_
  simp only [da_reference, jac]
  exact hasDerivAt_join4
    ((((hasDerivAt_h hδ p.1).mul_const (deriv (pitch l) p.2)).const_add 1).smul_const
      (tangent l p.2)) (hasDerivAt_const p.1 (0 : ℝ))

theorem da_da_reference (δ l : ℝ) (p : Plane) :
    da (da (reference δ l)) p =
      join4 (jac δ l p • accel l p.2 +
        (h δ p.1 * deriv (deriv (pitch l)) p.2) • tangent l p.2) 0 := by
  refine da_of_hasDerivAt (da_smooth (contDiff_reference δ l)) ?_
  have hd := ((smooth_slice (f := fun a => deriv (pitch a))
    (smooth_angle_deriv (f := pitch) contDiff_pitch) l).differentiable (by simp) p.2).hasDerivAt
  simp only [da_reference, jac]
  exact hasDerivAt_join4
    (((hd.const_mul (h δ p.1)).const_add 1).smul (hasDerivAt_tangent l p.2))
    (hasDerivAt_const p.2 (0 : ℝ))

end Derivatives

section Metric

theorem ruling_dot_tangent (l t : ℝ) : ruling l t ⬝ᵥ tangent l t = pitch l t := by
  rw [ruling, add_dotProduct, dotProduct_comm (binormal l t), tangent_dot_binormal,
    smul_dotProduct, unit_speed, smul_eq_mul, mul_one, zero_add]

theorem ruling_dot_binormal (l t : ℝ) : ruling l t ⬝ᵥ binormal l t = 1 := by
  simp [ruling, add_dotProduct, smul_dotProduct, unit_binormal, tangent_dot_binormal]

theorem ruling_sq (l t : ℝ) : ruling l t ⬝ᵥ ruling l t = 1 + pitch l t ^ 2 := by
  conv_lhs => rhs; rw [ruling]
  rw [dotProduct_add, dotProduct_smul, ruling_dot_tangent, ruling_dot_binormal, smul_eq_mul, sq]

variable {δ : ℝ}

theorem metric_uu (hδ : 0 < δ) (l : ℝ) (p : Plane) :
    du (reference δ l) p ⬝ᵥ du (reference δ l) p = 1 + du (theta δ l) p ^ 2 := by
  rw [du_reference hδ, join4_dot, smul_dotProduct, dotProduct_smul, ruling_sq, du_theta hδ,
    smul_eq_mul, smul_eq_mul]
  linear_combination radial_speed δ p.1

theorem metric_ua (hδ : 0 < δ) (l : ℝ) (p : Plane) :
    du (reference δ l) p ⬝ᵥ da (reference δ l) p =
      du (theta δ l) p * da (theta δ l) p := by
  rw [du_reference hδ, da_reference, join4_dot, smul_dotProduct, dotProduct_smul,
    ruling_dot_tangent, du_theta hδ, da_theta, smul_eq_mul, smul_eq_mul]
  ring

theorem metric_aa (δ l : ℝ) (p : Plane) :
    da (reference δ l) p ⬝ᵥ da (reference δ l) p = da (theta δ l) p ^ 2 := by
  rw [da_reference, join4_dot, smul_dotProduct, dotProduct_smul, unit_speed,
    da_theta, smul_eq_mul, smul_eq_mul]
  ring

theorem fderiv_decompose {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Plane → E) (p v : Plane) :
    fderiv ℝ f p v = v.1 • du f p + v.2 • da f p := by
  unfold du da
  rw [← map_smul, ← map_smul, ← map_add]
  congr 1
  ext <;> simp

/-- The induced metric in these coordinates is the pullback of du² + dθ². -/
theorem reference_metric (hδ : 0 < δ) (l : ℝ) (p v w : Plane) :
    fderiv ℝ (reference δ l) p v ⬝ᵥ fderiv ℝ (reference δ l) p w =
      v.1 * w.1 + fderiv ℝ (theta δ l) p v * fderiv ℝ (theta δ l) p w := by
  simp only [fderiv_decompose, add_dotProduct, dotProduct_add, smul_dotProduct,
    dotProduct_smul, smul_eq_mul, metric_uu hδ, metric_ua hδ, metric_aa,
    dotProduct_comm (da (reference δ l) p) (du (reference δ l) p)]
  ring

end Metric

section Frame

/-- Pair a linear relation among the four frame rows with a test vector. -/
private theorem frame_pair {J : Surface} {p : Plane} {x : Vec}
    (hx : x ᵥ* frame J p = 0) (v : Vec) :
    x 0 * (du J p ⬝ᵥ v) + x 1 * (da J p ⬝ᵥ v) +
    x 2 * (du (du J) p ⬝ᵥ v) + x 3 * (da (da J) p ⬝ᵥ v) = 0 := by
  have he := Matrix.dotProduct_mulVec x (frame J p) v
  rw [hx, zero_dotProduct, dotProduct, Fin.sum_univ_four] at he
  exact he

private theorem radial_independent {δ u x y : ℝ} (hδ : 0 < δ)
    (hh : x * h₁ δ u + y * h₂ δ u = 0)
    (hz : x * z₁ δ u + y * z₂ δ u = 0) : x = 0 ∧ y = 0 := by
  have hc : z₁ δ u * h₂ δ u - h₁ δ u * z₂ δ u ≠ 0 := by
    rw [radial_curvature]
    exact neg_ne_zero.mpr (one_div_ne_zero hδ.ne')
  constructor
  · apply (mul_eq_zero.mp _).resolve_right hc
    linear_combination h₂ δ u * hz - z₂ δ u * hh
  · apply (mul_eq_zero.mp _).resolve_right hc
    linear_combination z₁ δ u * hh - h₁ δ u * hz

variable {δ l : ℝ} {p : Plane}

/-- The binormal and fourth-axis pairings force the two radial coefficients
to vanish. Pairing next with the acceleration and tangent eliminates the
angular rows. This argument includes the turning points of the bending circle. -/
theorem frame_reference_ne_zero (hδ : 0 < δ) (hD : jac δ l p ≠ 0) :
    (frame (reference δ l) p).det ≠ 0 := by
  intro he
  obtain ⟨x, hx, hker⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr he
  have hp := frame_pair hker
  simp only [du_du_reference hδ, da_da_reference, du_reference hδ, da_reference] at hp
  have hB := hp (join4 (binormal l p.2) 0)
  have hZ := hp (join4 0 1)
  simp only [join4_dot, add_dotProduct, smul_dotProduct, smul_eq_mul, ruling_dot_binormal,
    tangent_dot_binormal, accel_dot_binormal, dotProduct_zero, mul_zero, mul_one,
    add_zero, zero_add] at hB hZ
  obtain ⟨h0, h2⟩ := radial_independent hδ hB hZ
  have hA := hp (join4 (accel l p.2) 0)
  simp only [h0, h2, zero_mul, join4_dot, add_dotProduct, smul_dotProduct, smul_eq_mul,
    tangent_dot_accel, mul_zero, add_zero, zero_add] at hA
  have h3 := (mul_eq_zero.mp hA).resolve_right
    (mul_ne_zero hD (zero_lt_one.trans_le (one_le_accel_sq l p.2)).ne')
  have hT := hp (join4 (tangent l p.2) 0)
  simp only [h0, h2, h3, zero_mul, join4_dot, smul_dotProduct, smul_eq_mul,
    unit_speed, mul_one, mul_zero, add_zero, zero_add] at hT
  have h1 := (mul_eq_zero.mp hT).resolve_right hD
  apply hx
  ext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3

theorem mixed_tangent (hδ : 0 < δ) (hD : jac δ l p ≠ 0) :
    du (da (reference δ l)) p =
      (h₁ δ p.1 * deriv (pitch l) p.2 / jac δ l p) • da (reference δ l) p := by
  rw [du_da_reference hδ, da_reference, smul_join4, smul_smul, mul_zero, div_mul_cancel₀ _ hD]

/-- The mixed derivative has only an angular tangent coefficient. -/
theorem reference_coefficients (hδ : 0 < δ) (hD : jac δ l p ≠ 0) :
    (fun i => coefficient (reference δ l) i p) =
      Pi.single 1 (h₁ δ p.1 * deriv (pitch l) p.2 / jac δ l p) := by
  let c := h₁ δ p.1 * deriv (pitch l) p.2 / jac δ l p
  let J := reference δ l
  have hm : du (da J) p = Pi.single 1 c ᵥ* frame J p := by
    rw [Matrix.single_vecMul]
    exact mixed_tangent hδ hD
  change du (da J) p ᵥ* (frame J p)⁻¹ = Pi.single 1 c
  rw [hm, Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr
    (frame_reference_ne_zero hδ hD)), Matrix.vecMul_one]

theorem mixed_diagonal_zero (hδ : 0 < δ) (hD : jac δ l p ≠ 0) :
    coefficient (reference δ l) 2 p = 0 ∧ coefficient (reference δ l) 3 p = 0 := by
  exact ⟨by simpa using congrFun (reference_coefficients hδ hD) 2,
         by simpa using congrFun (reference_coefficients hδ hD) 3⟩

theorem reference_denominator (hδ : 0 < δ) (hD : jac δ l p ≠ 0) :
    denominator (reference δ l) p = 1 := by
  rw [denominator, (mixed_diagonal_zero hδ hD).1]
  ring

end Frame

section Family

private theorem smooth_family {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → ℝ → E} (hf : ContDiff ℝ ∞ (fun x : ℝ × ℝ => f x.1 x.2)) :
    ContDiff ℝ ∞ (fun x : ℝ × Plane => f x.1 x.2.2) :=
  hf.fun_comp (g := fun x : ℝ × ℝ => f x.1 x.2)
    (f := fun y : ℝ × Plane => (y.1, y.2.2)) (by fun_prop)

/-- Joint smoothness in λ and the two coordinates, needed for interpolating
nearby ribbons on a fixed interval. -/
theorem contDiff_reference_family (δ : ℝ) :
    ContDiff ℝ ∞ (fun x : ℝ × Plane => reference δ x.1 x.2) := by
  unfold reference
  apply contDiff_join4
  · apply ContDiff.add
    · exact smooth_family (f := gamma) contDiff_gamma
    · apply ContDiff.smul
      · unfold h
        fun_prop
      · exact smooth_family (f := ruling) contDiff_ruling
  · unfold z
    fun_prop

theorem contDiff_theta_family (δ : ℝ) :
    ContDiff ℝ ∞ (fun x : ℝ × Plane => theta δ x.1 x.2) := by
  unfold theta
  apply ContDiff.add
  · fun_prop
  · apply ContDiff.mul
    · unfold h
      fun_prop
    · exact smooth_family (f := pitch) contDiff_pitch

theorem reflect4_join4 (x : V3) (a : ℝ) :
    reflect4 (join4 x a) = join4 (reflect x) a := rfl

theorem theta_neg (δ l u t : ℝ) : theta δ l (u, -t) = -theta δ l (u, t) := by
  simp [theta, pitch_neg, add_comm]

theorem reference_neg (δ l u t : ℝ) :
    reference δ l (u, -t) = reflect4 (reference δ l (u, t)) := by
  simp only [reference, gamma_neg, ruling_neg, reflect4_join4, reflect_add, reflect_smul]

theorem theta_shift (δ l u t : ℝ) :
    theta δ l (u, t + 2 * π) = theta δ l (u, t) + 2 * π := by
  simp only [theta, pitch_periodic l t]
  ring

theorem reference_periodic (δ l u : ℝ) :
    Function.Periodic (fun t => reference δ l (u, t)) (2 * π) := by
  intro t
  simp only [reference, gamma_periodic l t, ruling_periodic l t]

theorem h_periodic {δ : ℝ} (hδ : 0 < δ) : Function.Periodic (h δ) (2 * π * δ) := by
  intro u
  rw [h, add_div, mul_div_cancel_right₀ _ hδ.ne', Real.cos_add_two_pi, h]

theorem z_periodic {δ : ℝ} (hδ : 0 < δ) : Function.Periodic (z δ) (2 * π * δ) := by
  intro u
  rw [z, add_div, mul_div_cancel_right₀ _ hδ.ne', Real.sin_add_two_pi, z]

theorem theta_radial_periodic {δ : ℝ} (hδ : 0 < δ) (l t : ℝ) :
    Function.Periodic (fun u => theta δ l (u, t)) (2 * π * δ) := by
  intro u
  simp only [theta, h_periodic hδ u]

theorem reference_radial_periodic {δ : ℝ} (hδ : 0 < δ) (l t : ℝ) :
    Function.Periodic (fun u => reference δ l (u, t)) (2 * π * δ) := by
  intro u
  simp only [reference, h_periodic hδ u, z_periodic hδ u]

theorem theta_zero (δ : ℝ) (p : Plane) : theta δ 0 p = p.2 := by simp [theta, pitch_zero]
theorem theta_pi_div_two (δ : ℝ) (p : Plane) : theta δ (π / 2) p = p.2 := by
  simp [theta, pitch_pi_div_two]

theorem reference_zero (δ u t : ℝ) :
    reference δ 0 (u, t) = ![Real.cos t, Real.sin t, h δ u, z δ u] := by
  simp [reference, gamma_zero, ruling_zero, join4]

theorem reference_pi_div_two (δ u t : ℝ) :
    reference δ (π / 2) (u, t) =
      ![-Real.cos (3 * t) / 3, Real.sin (3 * t) / 3, -h δ u, z δ u] := by
  simp [reference, gamma_pi_div_two, ruling_pi_div_two, join4]

end Family

theorem injective_reference {δ l : ℝ} {p : Plane} (hδ : 0 < δ) (hD : jac δ l p ≠ 0) :
    Function.Injective (fderiv ℝ (reference δ l) p) := by
  intro v w hvw
  have he := reference_metric hδ l p (v - w) (v - w)
  rw [map_sub, hvw, sub_self, zero_dotProduct] at he
  have hz : (v - w).1 = 0 := by nlinarith [sq_nonneg (fderiv ℝ (theta δ l) p (v - w))]
  rw [hz, zero_mul, zero_add, eq_comm, mul_self_eq_zero, fderiv_decompose,
    hz, zero_smul, zero_add, smul_eq_mul, da_theta] at he
  exact sub_eq_zero.mp (Prod.ext hz ((mul_eq_zero.mp he).resolve_right hD))

/-- Section 9 in the explicit ruling coordinates. The same radius supplies
the metric identity, immersion, and the two open conditions of §8. -/
theorem flat_references :
    ∃ δ : ℝ, 0 < δ ∧ ∀ l ∈ Set.Icc (0 : ℝ) (π / 2),
      ContDiff ℝ ∞ (reference δ l) ∧ ∀ p : Plane,
      1 / 2 ≤ jac δ l p ∧
      Function.Injective (fderiv ℝ (reference δ l) p) ∧
      (∀ v w : Plane, fderiv ℝ (reference δ l) p v ⬝ᵥ fderiv ℝ (reference δ l) p w =
        v.1 * w.1 + fderiv ℝ (theta δ l) p v * fderiv ℝ (theta δ l) p w) ∧
      (frame (reference δ l) p).det ≠ 0 ∧
      coefficient (reference δ l) 2 p = 0 ∧ coefficient (reference δ l) 3 p = 0 ∧
      denominator (reference δ l) p = 1 := by
  obtain ⟨δ, hδ, hbound⟩ := exists_uniform_jac
  refine ⟨δ, hδ, fun l hl => ⟨contDiff_reference δ l, fun p => ?_⟩⟩
  have hp := hbound l hl p
  have hD : jac δ l p ≠ 0 := (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2) hp).ne'
  have hm := mixed_diagonal_zero hδ hD
  exact ⟨hp, injective_reference hδ hD, reference_metric hδ l p,
    frame_reference_ne_zero hδ hD, hm.1, hm.2, reference_denominator hδ hD⟩

end HyperbolicSpace.Ribbon
