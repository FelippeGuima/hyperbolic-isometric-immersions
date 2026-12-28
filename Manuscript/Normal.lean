import Manuscript.RibbonDerivatives

/-! The diagonal normal calculation and the normalized annihilator in §9. -/
noncomputable section
open scoped ContDiff Real
open HyperbolicSpace.Annulus HyperbolicSpace.Ribbon

namespace Manuscript

theorem normal_test {J : Surface} {p : Plane} {w : Vec} (v : Vec)
    (hu : du J p ⬝ᵥ w = 0) (ha : da J p ⬝ᵥ w = 0) :
    flatNormal J p v ⬝ᵥ w = v ⬝ᵥ w := by
  simp [flatNormal, sub_dotProduct, smul_dotProduct, hu, ha]

theorem normal_smul (J : Surface) (p : Plane) (k : ℝ) (v : Vec) :
    flatNormal J p (k • v) = k • flatNormal J p v := by
  simp only [flatNormal, smul_dotProduct, smul_sub, smul_smul, smul_eq_mul]

/-- The second unit normal z' B − h' e₄, evaluated before the change of angle. -/
def secondNormal (δ l : ℝ) (p : Plane) : Vec :=
  join4 (z₁ δ p.1 • binormal l p.2) (-h₁ δ p.1)

theorem secondNormal_unit (δ l : ℝ) (p : Plane) :
    secondNormal δ l p ⬝ᵥ secondNormal δ l p = 1 := by
  simp only [secondNormal, join4_dot, smul_dotProduct, dotProduct_smul, unit_binormal,
    smul_eq_mul]
  linear_combination radial_speed δ p.1

variable {δ l : ℝ}

theorem bent_metric (hδ : 0 < δ) (hD : ∀ p, 0 < jac δ l p) (p : Plane) :
    flatMetric (bent δ l) p := by
  obtain ⟨q,rfl⟩ := (shearBijective hD).2 p
  intro v w
  simp only [fderiv_decompose, du_bent hδ hD, da_bent hD, add_dotProduct,
    dotProduct_add, smul_dotProduct, dotProduct_smul, join4_dot, unit_binormal, unit_speed,
    tangent_dot_binormal, dotProduct_comm (binormal l q.2) (tangent l q.2), smul_eq_mul]
  linear_combination v.1 * w.1 * radial_speed δ q.1

theorem flatMetric.injective {J : Surface} {p : Plane} (hm : flatMetric J p) :
    Function.Injective (fderiv ℝ J p) := by
  intro x y e
  have H := hm (x-y) (x-y)
  rw [map_sub,e,sub_self,zero_dotProduct] at H
  apply sub_eq_zero.mp
  apply Prod.ext
  · change (x-y).1 = 0
    nlinarith [sq_nonneg (x-y).2]
  · change (x-y).2 = 0
    nlinarith [sq_nonneg (x-y).1]

theorem secondNormal_perp (hδ : 0 < δ) (hD : ∀ p, 0 < jac δ l p) (p : Plane) :
    du (bent δ l) (shear (theta δ l) p) ⬝ᵥ secondNormal δ l p = 0 ∧
    da (bent δ l) (shear (theta δ l) p) ⬝ᵥ secondNormal δ l p = 0 := by
  rw [du_bent hδ hD, da_bent hD]
  simp only [secondNormal, join4_dot, smul_dotProduct, dotProduct_smul, unit_binormal,
    smul_eq_mul, tangent_dot_binormal]
  constructor <;> ring

theorem angle_secondNormal (hδ : 0 < δ) (hD : ∀ p, 0 < jac δ l p) (p : Plane) :
    angleForm (bent δ l) (shear (theta δ l) p) ⬝ᵥ secondNormal δ l p = 0 := by
  obtain ⟨hu, ha⟩ := secondNormal_perp hδ hD p
  rw [angleForm, normal_test _ hu ha, da_da_bent hD]
  simp [secondNormal, join4_dot, smul_dotProduct, dotProduct_smul, accel_dot_binormal]

theorem radial_secondNormal (hδ : 0 < δ) (hD : ∀ p, 0 < jac δ l p) (p : Plane) :
    radialForm (bent δ l) (shear (theta δ l) p) ⬝ᵥ secondNormal δ l p = -(1 / δ) := by
  obtain ⟨hu, ha⟩ := secondNormal_perp hδ hD p
  rw [radialForm, normal_test _ hu ha, du_du_bent hδ hD, da_da_bent hD]
  simp only [secondNormal, join4_dot, add_dotProduct, smul_dotProduct, dotProduct_smul,
    unit_binormal, smul_eq_mul, accel_dot_binormal]
  linear_combination radial_curvature δ p.1

theorem bent_angle_ne (hδ : 0 < δ) (hD : ∀ p, 0 < jac δ l p) (p : Plane) :
    angleForm (bent δ l) (shear (theta δ l) p) ≠ 0 := by
  let v := join4 (accel l p.2) 0
  have hu : du (bent δ l) (shear (theta δ l) p) ⬝ᵥ v = 0 := by
    rw [du_bent hδ hD]
    simp [v, join4_dot, smul_dotProduct, dotProduct_comm (binormal l p.2) (accel l p.2),
      accel_dot_binormal]
  have ha : da (bent δ l) (shear (theta δ l) p) ⬝ᵥ v = 0 := by
    rw [da_bent hD]
    simp [v, join4_dot, tangent_dot_accel]
  have hp : 0 < angleForm (bent δ l) (shear (theta δ l) p) ⬝ᵥ v := by
    rw [angleForm, normal_test _ hu ha, da_da_bent hD, smul_dotProduct, smul_eq_mul]
    apply mul_pos (inv_pos.mpr (hD p))
    simpa [v, join4_dot] using (zero_lt_one.trans_le (one_le_accel_sq l p.2))
  intro h
  rw [h, zero_dotProduct] at hp
  exact (lt_irrefl _) hp

theorem bent_independent (hδ : 0 < δ) (hD : ∀ p, 0 < jac δ l p) (p : Plane) :
    independentForms (bent δ l) p := by
  obtain ⟨q,rfl⟩ := (shearBijective hD).2 p
  intro a b eq
  have e := congrArg (fun v : Vec => v ⬝ᵥ secondNormal δ l q) eq
  simp only [add_dotProduct, smul_dotProduct, smul_eq_mul, radial_secondNormal hδ hD,
    angle_secondNormal hδ hD, mul_zero, add_zero, zero_dotProduct] at e
  have ha := (mul_eq_zero.mp e).resolve_right (neg_ne_zero.mpr (one_div_ne_zero hδ.ne'))
  rw [ha, zero_smul, zero_add] at eq
  exact ⟨ha, (smul_eq_zero.mp eq).resolve_right (bent_angle_ne hδ hD q)⟩

theorem bent_annihilator (hD : ∀ p, 0 < jac δ l p) (p : Plane) :
    killsForm (bent δ l) (shear (theta δ l) p) 0 (2 * du (theta δ l) p) := by
  rw [killsForm, zero_smul, zero_add, mixedForm, du_da_bent hD, normal_smul, angleForm,
    neg_smul, smul_neg, smul_smul, neg_add_cancel]

theorem annihilator_unique {J : Surface} {p : Plane} (hi : independentForms J p)
    {a b c d : ℝ} (h : killsForm J p a b) (k : killsForm J p c d) : a = c ∧ b = d := by
  unfold killsForm at h k
  have he : (a-c) • radialForm J p + (b-d) • angleForm J p = 0 := by
    rw [sub_smul, sub_smul]
    calc
      _ = (a • radialForm J p + (2:ℝ) • mixedForm J p + b • angleForm J p) -
          (c • radialForm J p + (2:ℝ) • mixedForm J p + d • angleForm J p) := by abel
      _ = 0 := by rw [h, k, sub_self]
  exact ⟨sub_eq_zero.mp (hi _ _ he).1, sub_eq_zero.mp (hi _ _ he).2⟩

end Manuscript
