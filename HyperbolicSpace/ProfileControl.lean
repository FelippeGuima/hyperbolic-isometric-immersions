import HyperbolicSpace.Ribbon
import HyperbolicSpace.Families

/-! Uniform control of the ribbon formulas after substituting a parameter
that depends on the radial coordinate. Angular differentiation holds the
parameter fixed, so the Frenet identities still apply along each circle. -/

noncomputable section
open scoped ContDiff Matrix
open Filter HyperbolicSpace.Annulus

namespace HyperbolicSpace.Ribbon

variable {ι : Type} {L : Filter ι} {l : ι → ℝ → ℝ}

private theorem controlled_frequency (L : Filter ι) (a : ℝ) :
    Controlled L (fun _ p => Real.sin (a * p.2)) ∧
    Controlled L (fun _ p => Real.cos (a * p.2)) := by
  simpa only [add_zero] using controlled_sin_cos_affine (L := L) (M := |a|)
    (fun _ => a) (fun _ => 0) (.of_forall fun _ => le_rfl)

theorem controlled_gamma (hl : Controlled L (fun t p => l t p.1)) (i : Fin 3) :
    Controlled L (fun t p => gamma (l t p.1) p.2 i) := by
  have hc : Controlled L (fun t p => Real.cos (l t p.1)^2) := by
    simpa only [sq] using hl.cos.mul hl.cos
  have hs : Controlled L (fun t p => Real.sin (l t p.1)^2 / 3) := by
    simpa only [sq, div_eq_mul_inv] using
      (hl.sin.mul hl.sin).mul (controlled_const L (3:ℝ)⁻¹)
  have h₁ : Controlled L (fun _ p => Real.sin p.2) ∧
      Controlled L (fun _ p => Real.cos p.2) := by
    simpa only [one_mul] using controlled_frequency L 1
  have h₃ := controlled_frequency L 3
  fin_cases i
  · exact (hc.mul h₁.2).sub (hs.mul h₃.2)
  · exact (hc.mul h₁.1).add (hs.mul h₃.1)
  · exact (hl.cos.mul hl.sin).mul (controlled_frequency L 2).2

private theorem controlled_angle_derivative {F G : ℝ → ℝ → V3}
    (hd : ∀ a b, HasDerivAt (F a) (G a b) b) (i : Fin 3)
    (hf : Controlled L (fun t p => F (l t p.1) p.2 i)) :
    Controlled L (fun t p => G (l t p.1) p.2 i) := by
  apply (hf.diff true).congr
  filter_upwards [hf.smooth] with t ht
  funext p
  exact da_of_hasDerivAt (p := p) ht (hasDerivAt_pi.mp (hd (l t p.1) p.2) i)

theorem controlled_tangent (hl : Controlled L (fun t p => l t p.1)) (i : Fin 3) :
    Controlled L (fun t p => tangent (l t p.1) p.2 i) :=
  controlled_angle_derivative hasDerivAt_gamma i (controlled_gamma hl i)

theorem controlled_accel (hl : Controlled L (fun t p => l t p.1)) (i : Fin 3) :
    Controlled L (fun t p => accel (l t p.1) p.2 i) :=
  controlled_angle_derivative hasDerivAt_tangent i (controlled_tangent hl i)

private theorem controlled_dot {U V : ι → Plane → V3}
    (hu : ∀ i, Controlled L (fun t p => U t p i))
    (hv : ∀ i, Controlled L (fun t p => V t p i)) :
    Controlled L (fun t p => U t p ⬝ᵥ V t p) := by
  have h (i : Fin 3) := (hu i).mul (hv i)
  simp only [dotProduct, Fin.sum_univ_three]
  exact ((h 0).add (h 1)).add (h 2)

private theorem controlled_cross {U V : ι → Plane → V3}
    (hu : ∀ i, Controlled L (fun t p => U t p i))
    (hv : ∀ i, Controlled L (fun t p => V t p i)) (i : Fin 3) :
    Controlled L (fun t p => crossProduct (U t p) (V t p) i) := by
  have h (j k : Fin 3) := (hu j).mul (hv k)
  fin_cases i
  · exact (h 1 2).sub (h 2 1)
  · exact (h 2 0).sub (h 0 2)
  · exact (h 0 1).sub (h 1 0)

theorem controlled_curvature (hl : Controlled L (fun t p => l t p.1)) :
    Controlled L (fun t p => curvature (l t p.1) p.2) :=
  (controlled_dot (controlled_accel hl) (controlled_accel hl)).sqrt zero_lt_one
    (.of_forall fun _ _ => one_le_accel_sq _ _)

theorem controlled_binormal (hl : Controlled L (fun t p => l t p.1)) (i : Fin 3) :
    Controlled L (fun t p => binormal (l t p.1) p.2 i) := by
  have h := (controlled_curvature hl).inv (guarded_of_lower zero_lt_one
    (.of_forall fun _ _ => one_le_curvature _ _))
  exact h.mul (controlled_cross (controlled_tangent hl) (controlled_accel hl) i)

theorem controlled_deriv_binormal (hl : Controlled L (fun t p => l t p.1)) (i : Fin 3) :
    Controlled L (fun t p => deriv (binormal (l t p.1)) p.2 i) := by
  have hd (a b : ℝ) : HasDerivAt (binormal a) (deriv (binormal a) b) b :=
    ((smooth_slice (f := binormal) contDiff_binormal a).differentiable (by simp) b).hasDerivAt
  exact controlled_angle_derivative (G := fun a => deriv (binormal a)) hd i
    (controlled_binormal hl i)

theorem controlled_pitch (hl : Controlled L (fun t p => l t p.1)) :
    Controlled L (fun t p => pitch (l t p.1) p.2) :=
  (controlled_dot (controlled_deriv_binormal hl) (controlled_accel hl)).neg.div
    (controlled_dot (controlled_accel hl) (controlled_accel hl))
    (guarded_of_lower zero_lt_one (.of_forall fun _ _ => one_le_accel_sq _ _))

theorem controlled_ruling (hl : Controlled L (fun t p => l t p.1)) (i : Fin 3) :
    Controlled L (fun t p => ruling (l t p.1) p.2 i) :=
  (controlled_binormal hl i).add ((controlled_pitch hl).mul (controlled_tangent hl i))

/-- The radial phase need not be bounded. Its slope is fixed across the family. -/
private theorem controlled_bending (L : Filter ι) (δ : ℝ) :
    Controlled L (fun _ p => Real.sin (p.1 / δ)) ∧
    Controlled L (fun _ p => Real.cos (p.1 / δ)) := by
  simpa only [add_zero, div_eq_mul_inv, mul_comm δ⁻¹] using
    controlled_sin_cos_radial (L := L) (M := |δ⁻¹|)
      (fun _ => δ⁻¹) (fun _ => 0) (.of_forall fun _ => le_rfl)

theorem controlled_h (δ : ℝ) : Controlled L (fun _ p => h δ p.1) :=
  (controlled_const L δ).mul (controlled_bending L δ).2

theorem controlled_z (δ : ℝ) : Controlled L (fun _ p => z δ p.1) :=
  (controlled_const L δ).mul (controlled_bending L δ).1

theorem controlled_h₁ (δ : ℝ) : Controlled L (fun _ p => h₁ δ p.1) :=
  (controlled_bending L δ).1.neg

theorem controlled_z₁ (δ : ℝ) : Controlled L (fun _ p => z₁ δ p.1) :=
  (controlled_bending L δ).2

theorem controlled_h₂ (δ : ℝ) : Controlled L (fun _ p => h₂ δ p.1) := by
  simpa only [h₂, div_eq_mul_inv] using
    (controlled_bending L δ).2.neg.mul (controlled_const L δ⁻¹)

theorem controlled_z₂ (δ : ℝ) : Controlled L (fun _ p => z₂ δ p.1) := by
  simpa only [z₂, div_eq_mul_inv] using
    (controlled_bending L δ).1.neg.mul (controlled_const L δ⁻¹)

/-- The bounded correction to the original angular variable. -/
theorem controlled_angle_shift (δ : ℝ) (hl : Controlled L (fun t p => l t p.1)) :
    Controlled L (fun t p => h δ p.1 * pitch (l t p.1) p.2) :=
  (controlled_h δ).mul (controlled_pitch hl)

/-- Componentwise control of the bent references with varying radial parameter. -/
theorem controlled_reference (δ : ℝ) (hl : Controlled L (fun t p => l t p.1)) (i : Fin 4) :
    Controlled L (fun t p => reference δ (l t p.1) p i) := by
  have h (j : Fin 3) := (controlled_gamma hl j).add ((controlled_h δ).mul
    (controlled_ruling hl j))
  fin_cases i
  · exact h 0
  · exact h 1
  · exact h 2
  · exact controlled_z δ

end HyperbolicSpace.Ribbon
