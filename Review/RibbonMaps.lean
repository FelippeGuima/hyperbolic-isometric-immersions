import Manuscript.Angle
import Review.IndependentRibbons

/-! Comparing the two §9 constructions before taking any surface derivatives.
The independent formulas use the hyperplane x₄ = 0 in ℝ⁴ for all Frenet data. -/
noncomputable section
open scoped Real ContDiff
open HyperbolicSpace.Annulus HyperbolicSpace.Ribbon

namespace Manuscript.RibbonReview

theorem gamma_eq (l : ℝ) : IndependentRibbons.gamma l = fun t => join4 (gamma l t) 0 := by
  funext t i
  fin_cases i <;>
    simp [IndependentRibbons.gamma, IndependentRibbons.ζ₁, IndependentRibbons.ζ₃,
      IndependentRibbons.e₃, gamma, join4] <;> ring

theorem tangent_eq (l : ℝ) :
    IndependentRibbons.tangent l = fun t => join4 (tangent l t) 0 := by
  funext t
  rw [IndependentRibbons.tangent, gamma_eq]
  exact (hasDerivAt_join4 (hasDerivAt_gamma l t) (hasDerivAt_const t (0 : ℝ))).deriv

theorem accel_eq (l t : ℝ) :
    deriv (IndependentRibbons.tangent l) t = join4 (accel l t) 0 := by
  rw [tangent_eq]
  exact (hasDerivAt_join4 (hasDerivAt_tangent l t) (hasDerivAt_const t (0 : ℝ))).deriv

theorem curvature_eq (l t : ℝ) : IndependentRibbons.curvature l t = curvature l t := by
  simp [IndependentRibbons.curvature, accel_eq, join4_dot, curvature]

theorem principalNormal_eq (l t : ℝ) :
    IndependentRibbons.principalNormal l t = (curvature l t)⁻¹ • join4 (accel l t) 0 := by
  rw [IndependentRibbons.principalNormal, curvature_eq, accel_eq]

theorem binormal_eq (l : ℝ) :
    IndependentRibbons.binormal l = fun t => join4 (binormal l t) 0 := by
  have cross (x y : V3) :
      IndependentRibbons.cross3 (join4 x 0) (join4 y 0) = join4 (crossProduct x y) 0 := rfl
  funext t
  rw [IndependentRibbons.binormal, tangent_eq, principalNormal_eq, smul_join4, mul_zero,
    cross, map_smul, binormal]

theorem deriv_binormal_eq (l t : ℝ) :
    deriv (IndependentRibbons.binormal l) t = join4 (deriv (binormal l) t) 0 := by
  rw [binormal_eq]
  have hd := ((smooth_slice (f := binormal) contDiff_binormal l).differentiable (by simp) t)
  exact (hasDerivAt_join4 hd.hasDerivAt (hasDerivAt_const t (0 : ℝ))).deriv

/-- Dividing −⟨B′,N⟩ by κ gives −⟨B′,T′⟩ / ⟨T′,T′⟩. -/
theorem pitch_eq : IndependentRibbons.pitch = pitch := by
  funext l t
  rw [IndependentRibbons.pitch, IndependentRibbons.torsion, deriv_binormal_eq,
    principalNormal_eq, curvature_eq, dotProduct_smul, smul_eq_mul, join4_dot, mul_zero,
    add_zero, pitch, ← curvature_sq]
  have hk := curvature_pos l t
  field_simp

theorem width_iff (v₀ : ℝ) : validWidth v₀ ↔ IndependentRibbons.goodWidth v₀ := by
  rw [IndependentRibbons.goodWidth, pitch_eq]
  rfl

theorem angle_eq (l v : ℝ) :
    IndependentRibbons.rulingAngle l v = fun t => t + v * pitch l t := by
  unfold IndependentRibbons.rulingAngle
  rw [pitch_eq]

/-- The plane inverse and the one-variable inverse select the same lift of η. -/
theorem unshear_eq {δ l : ℝ} (hD : ∀ p, 0 < jac δ l p) (u θ : ℝ) :
    unshear (theta δ l) (u, θ) = (u, IndependentRibbons.η l (h δ u) θ) := by
  have hb := angularBijective l (h δ u) (fun t => hD (u, t))
  rw [IndependentRibbons.η, angle_eq]
  apply (shearBijective hD).1
  rw [unshear, Function.rightInverse_invFun (shearBijective hD).2 (u, θ)]
  symm
  exact Prod.ext rfl (Function.rightInverse_invFun hb.2 θ)

theorem bent_eq {δ l : ℝ} (hD : ∀ p, 0 < jac δ l p) :
    Manuscript.bent δ l = IndependentRibbons.bent δ l := by
  funext ⟨u, θ⟩
  rw [Manuscript.bent, Function.comp_apply, unshear_eq hD, reference]
  have join (x y w : V3) (a b c : ℝ) :
      join4 (x + a • (y + b • w)) c =
        join4 x 0 + a • (join4 y 0 + b • join4 w 0) + c • IndependentRibbons.e₄ := by
    funext i
    fin_cases i <;> simp [join4, IndependentRibbons.e₄, mul_add]
  simp only [ruling, IndependentRibbons.bent, IndependentRibbons.ribbon,
    gamma_eq, tangent_eq, binormal_eq, pitch_eq, join]
  rfl

/-- The smooth Frenet data, nonempty choice of widths and genuine inverse
required in the independent reading already hold before Lemma 9.1. -/
theorem prerequisites : IndependentRibbons.ribbonPrerequisites := by
  refine ⟨fun l _ => ?_, ?_, ?_⟩
  · rw [gamma_eq, binormal_eq, pitch_eq]
    refine ⟨contDiff_join4 (smooth_slice (f := gamma) contDiff_gamma l) contDiff_const,
      contDiff_join4 (smooth_slice (f := binormal) contDiff_binormal l) contDiff_const,
      smooth_slice (f := pitch) contDiff_pitch l, fun t => ?_⟩
    simp [tangent_eq, join4_dot, unit_speed, curvature_eq, one_le_curvature]
  · obtain ⟨v₀, hw⟩ := validWidth_exists
    exact ⟨v₀, (width_iff v₀).mp hw⟩
  · intro v₀ hw l hl v hv
    rw [angle_eq]
    exact angularBijective l v (((width_iff v₀).mpr hw).2 l hl v hv)

end Manuscript.RibbonReview
