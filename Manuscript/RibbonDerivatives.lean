import Manuscript.Angle

/-! Compute the five derivatives in §9 in the manuscript's (u, θ) coordinates.
They are evaluated at (u, Θ(u, η)); the second variable in a right side is η. -/
noncomputable section
open scoped ContDiff Real
open HyperbolicSpace.Annulus HyperbolicSpace.Ribbon
namespace Manuscript

section Chain

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {G : Plane → E}
  {Θ : Plane → ℝ}

theorem shear_da (hG : ContDiff ℝ ∞ G) (hΘ : ContDiff ℝ ∞ Θ) (p : Plane) :
    da (G ∘ shear Θ) p = da Θ p • da G (shear Θ p) := by
  change fderiv ℝ (G ∘ shear Θ) p (0,1) = _
  rw [fderiv_comp p (hG.differentiable (by simp) _) ((contDiff_shear hΘ).differentiable (by simp) _),
      ContinuousLinearMap.comp_apply, fderiv_shear hΘ, fderiv_decompose G]
  simp only [zero_smul, zero_add, da]

theorem shear_du (hG : ContDiff ℝ ∞ G) (hΘ : ContDiff ℝ ∞ Θ) (p : Plane) :
    du (G ∘ shear Θ) p = du G (shear Θ p) + du Θ p • da G (shear Θ p) := by
  change fderiv ℝ (G ∘ shear Θ) p (1,0) = _
  rw [fderiv_comp p (hG.differentiable (by simp) _) ((contDiff_shear hΘ).differentiable (by simp) _),
      ContinuousLinearMap.comp_apply, fderiv_shear hΘ, fderiv_decompose G]
  simp only [one_smul, du]

end Chain

variable {δ l : ℝ}

theorem da_bent (hD : ∀ p, 0 < jac δ l p) (p : Plane) :
    da (bent δ l) (shear (theta δ l) p) = join4 (tangent l p.2) 0 := by
  have d := shear_da (bent_smooth hD) (contDiff_theta δ l) p
  rw [show bent δ l ∘ shear (theta δ l) = reference δ l from funext (bent_shear hD),
    da_reference, da_theta] at d
  apply (smul_right_inj (hD p).ne').mp
  rw [← d, smul_join4, mul_zero]

theorem du_bent (hδ : 0 < δ) (hD : ∀ p, 0 < jac δ l p) (p : Plane) :
    du (bent δ l) (shear (theta δ l) p) =
      join4 (h₁ δ p.1 • binormal l p.2) (z₁ δ p.1) := by
  have d := shear_du (bent_smooth hD) (contDiff_theta δ l) p
  rw [show bent δ l ∘ shear (theta δ l) = reference δ l from funext (bent_shear hD),
    du_reference hδ, da_bent hD, du_theta hδ] at d
  rw [← add_left_inj ((h₁ δ p.1 * pitch l p.2) • join4 (tangent l p.2) 0), ← d]
  ext i
  fin_cases i <;> simp [join4, ruling, mul_add, mul_assoc]

theorem da_da_bent (hD : ∀ p, 0 < jac δ l p) (p : Plane) :
    da (da (bent δ l)) (shear (theta δ l) p) =
      (jac δ l p)⁻¹ • join4 (accel l p.2) 0 := by
  have h := da_smooth (bent_smooth hD)
  have hv := da_of_hasDerivAt (p := p) (h.comp (contDiff_shear (contDiff_theta δ l)))
    (v := join4 (accel l p.2) 0) (by
      simp only [Function.comp_apply, da_bent hD]
      exact hasDerivAt_join4 (hasDerivAt_tangent l p.2) (hasDerivAt_const p.2 0))
  rw [shear_da h (contDiff_theta δ l), da_theta] at hv
  rw [← hv, inv_smul_smul₀ (hD p).ne']

theorem du_da_bent (hD : ∀ p, 0 < jac δ l p) (p : Plane) :
    du (da (bent δ l)) (shear (theta δ l) p) =
      -du (theta δ l) p • da (da (bent δ l)) (shear (theta δ l) p) := by
  have h := da_smooth (bent_smooth hD)
  have hv := du_of_hasDerivAt (p := p) (h.comp (contDiff_shear (contDiff_theta δ l)))
    (v := 0) (by
      simp only [Function.comp_apply, da_bent hD]
      exact hasDerivAt_const p.1 _)
  rw [shear_du h (contDiff_theta δ l)] at hv
  rw [neg_smul, ← eq_neg_iff_add_eq_zero.mpr hv]

theorem du_du_bent (hδ : 0 < δ) (hD : ∀ p, 0 < jac δ l p) (p : Plane) :
    du (du (bent δ l)) (shear (theta δ l) p) =
      join4 (h₂ δ p.1 • binormal l p.2) (z₂ δ p.1) +
      (du (theta δ l) p)^2 • da (da (bent δ l)) (shear (theta δ l) p) := by
  have hs := du_smooth (bent_smooth hD)
  have hv := du_of_hasDerivAt (p := p) (hs.comp (contDiff_shear (contDiff_theta δ l)))
    (v := join4 (h₂ δ p.1 • binormal l p.2) (z₂ δ p.1)) (by
      simp only [Function.comp_apply, du_bent hδ hD]
      exact hasDerivAt_join4 ((hasDerivAt_h₁ δ p.1).smul_const (binormal l p.2))
        (hasDerivAt_z₁ δ p.1))
  rw [shear_du hs (contDiff_theta δ l), da_du (bent_smooth hD).contDiffAt, du_da_bent hD,
    neg_smul, smul_neg, smul_smul, ← sq] at hv
  exact sub_eq_iff_eq_add.mp (by simpa only [sub_eq_add_neg] using hv)

end Manuscript
