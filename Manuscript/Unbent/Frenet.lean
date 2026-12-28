import Manuscript.Angle

/-! The Frenet conventions and the ruling calculation in §9. -/
noncomputable section
open scoped ContDiff Real Matrix
open HyperbolicSpace.Ribbon
namespace Manuscript.Unbent

def principal (l t : ℝ) : V3 := (curvature l t)⁻¹ • accel l t
def torsion (l t : ℝ) : ℝ := -(deriv (binormal l) t ⬝ᵥ principal l t)

theorem accel_eq (l t : ℝ) : accel l t = curvature l t • principal l t :=
  (smul_inv_smul₀ (curvature_pos l t).ne' (accel l t)).symm

theorem unit_principal (l t : ℝ) : principal l t ⬝ᵥ principal l t = 1 := by
  rw [principal,smul_dotProduct,dotProduct_smul,← curvature_sq,smul_eq_mul,smul_eq_mul]
  have hc := curvature_pos l t
  field_simp

theorem tangent_principal (l t : ℝ) : tangent l t ⬝ᵥ principal l t = 0 := by
  rw [principal,dotProduct_smul,tangent_dot_accel,smul_zero]

theorem principal_binormal (l t : ℝ) : principal l t ⬝ᵥ binormal l t = 0 := by
  rw [principal,smul_dotProduct,accel_dot_binormal,smul_zero]

theorem torsion_eq (l t : ℝ) : torsion l t = pitch l t * curvature l t := by
  rw [torsion,deriv_binormal,accel_eq,smul_dotProduct,smul_dotProduct,
    unit_principal,smul_eq_mul,smul_eq_mul]
  ring

theorem pitch_eq (l t : ℝ) : pitch l t = torsion l t / curvature l t := by
  rw [torsion_eq,mul_div_cancel_right₀ _ (curvature_pos l t).ne']

theorem smooth_principal : ContDiff ℝ ∞ (fun x : ℝ × ℝ => principal x.1 x.2) :=
  (contDiff_curvature.inv fun x => (curvature_pos x.1 x.2).ne').smul contDiff_accel

theorem smooth_torsion : ContDiff ℝ ∞ (fun x : ℝ × ℝ => torsion x.1 x.2) := by
  simp only [torsion_eq]
  exact contDiff_pitch.mul contDiff_curvature

theorem principal_periodic (l : ℝ) : Function.Periodic (principal l) (2 * π) := by
  intro t
  rw [principal,curvature_periodic l t,accel_periodic l t]
  rfl

theorem torsion_periodic (l : ℝ) : Function.Periodic (torsion l) (2 * π) := by
  intro t
  rw [torsion_eq,pitch_periodic l t,curvature_periodic l t,← torsion_eq]

theorem principal_neg (l t : ℝ) : principal l (-t) = reflect (principal l t) := by
  rw [principal,curvature_neg,accel_neg,← reflect_smul]
  rfl

theorem torsion_neg (l t : ℝ) : torsion l (-t) = -torsion l t := by
  rw [torsion_eq,pitch_neg,curvature_neg,neg_mul,← torsion_eq]

theorem tangent_deriv (l t : ℝ) :
    HasDerivAt (tangent l) (curvature l t • principal l t) t := by
  rw [← accel_eq]
  exact hasDerivAt_tangent l t

theorem binormal_deriv (l t : ℝ) :
    HasDerivAt (binormal l) ((-torsion l t) • principal l t) t := by
  rw [torsion_eq,← neg_mul, mul_smul, ← accel_eq]
  exact hasDerivAt_binormal l t

theorem arbitrary_ruling (l t : ℝ) {q : ℝ → ℝ} {d : ℝ} (hd : HasDerivAt q d t) :
    HasDerivAt (fun s => binormal l s + q s • tangent l s)
      (d • tangent l t + (curvature l t * q t - torsion l t) • principal l t) t := by
  have h := (binormal_deriv l t).add (hd.smul (tangent_deriv l t))
  rw [mul_comm (curvature l t),sub_smul,mul_smul,sub_eq_add_neg,← neg_smul]
  convert h using 1
  abel

theorem binormal_translate_speed (l v t : ℝ) :
    let v' := deriv (fun s => gamma l s + v • binormal l s) t
    v' ⬝ᵥ v' = 1 + v^2 * torsion l t ^ 2 := by
  have h := (hasDerivAt_gamma l t).add ((binormal_deriv l t).const_smul v)
  dsimp only
  erw [h.deriv]
  simp only [add_dotProduct,dotProduct_add,dotProduct_smul,smul_dotProduct,unit_speed,
    dotProduct_comm (principal l t) (tangent l t),tangent_principal,unit_principal,smul_eq_mul]
  ring

theorem binormal_translate_changes_speed (l : ℝ) {v t : ℝ} (hv : v ≠ 0)
    (ht : torsion l t ≠ 0) :
    let v' := deriv (fun s => gamma l s + v • binormal l s) t
    1 < v' ⬝ᵥ v' := by
  dsimp only
  rw [binormal_translate_speed]
  exact lt_add_of_pos_right _ (mul_pos (sq_pos_of_ne_zero hv) (sq_pos_of_ne_zero ht))

end Manuscript.Unbent
