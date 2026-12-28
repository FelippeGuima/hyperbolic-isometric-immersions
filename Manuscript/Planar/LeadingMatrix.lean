import HyperbolicSpace.Definitions
import Manuscript.Planar.Twist

/- The shared definitions for this module are in HyperbolicSpace.Definitions. -/

/-! The leading four rows in §5, ordered as Y, aC, X/a, Xₜ/a. -/

noncomputable section
open Real
open scoped ContDiff Matrix

namespace HyperbolicPlane.Profiles.Planar
open IndependentApproximation (Y a planeDet Y_planar deriv_Y_planar seed_frame)

def modelDirection (g : Geometry) (p : Plane) : V 4 :=
  ![0,0,cos (phase g p),sin (phase g p)]

def modelPerp (g : Geometry) (p : Plane) : V 4 :=
  ![0,0,-sin (phase g p),cos (phase g p)]

def referenceRows (g : Geometry) (p : Plane) : Matrix (Fin 4) (Fin 4) ℝ :=
  ![seedY g.seed g.c p.1, cosh p.1 • deriv (seedY g.seed g.c) p.1,
    (cosh p.1)⁻¹ • modelX g p, (cosh p.1)⁻¹ • dt (modelX g) p]

variable {g : Geometry}

private theorem det_blocks (X : Matrix (Fin 4) (Fin 4) ℝ)
    (h₀ : X 0 3 = 0) (h₁ : X 1 3 = 0) (ha : X 0 2 = 0) (hb : X 1 2 = 0) :
    X.det = (X 0 0*X 1 1-X 0 1*X 1 0) * (X 2 2*X 3 3-X 2 3*X 3 2) := by
  rw [Matrix.det_succ_column X 3, Fin.sum_univ_four, h₀, h₁]
  simp only [mul_zero, zero_mul, zero_add, Matrix.det_fin_three, Matrix.submatrix_apply]
  change (-1:ℝ)^5 * X 2 3 * (X 0 0*X 1 1*X 3 2-X 0 0*X 1 2*X 3 1-X 0 1*X 1 0*X 3 2+
    X 0 1*X 1 2*X 3 0+X 0 2*X 1 0*X 3 1-X 0 2*X 1 1*X 3 0) +
    (-1:ℝ)^6 * X 3 3 * (X 0 0*X 1 1*X 2 2-X 0 0*X 1 2*X 2 1-X 0 1*X 1 0*X 2 2+
    X 0 1*X 1 2*X 2 0+X 0 2*X 1 0*X 2 1-X 0 2*X 1 1*X 2 0) = _
  rw [ha,hb]
  ring

theorem modelX_eq (hg : Admissible g.seed g.speed g.c g.E) (p : Plane) :
    modelX g p = g.c • e₁ + radius g p.1 • modelDirection g p := by
  rw [modelX, fullX, splitD_eq hg]
  congr 1
  unfold velocity
  congr 1
  ext i
  fin_cases i <;>
    simp [liftVec, hg.2.2.2.2, normalFrame, unitLoop, rotate, modelDirection, phase,
      Real.sin_add, Real.cos_add]

theorem model_radius_smooth (hg : Admissible g.seed g.speed g.c g.E) :
    ContDiff ℝ ∞ (radius g) := by
  rw [funext (radius_eq hg)]
  exact ((Real.contDiff_cosh.pow 2).sub contDiff_const).sqrt fun t =>
    (IndependentApproximation.seed_defect_pos hg.2.1 hg.2.2.1 t).ne'

theorem modelX_smooth (hg : Admissible g.seed g.speed g.c g.E) : ContDiff ℝ ∞ (modelX g) := by
  have he : ContDiff ℝ ∞ (modelDirection g) := by
    apply contDiff_pi.mpr
    intro i
    fin_cases i
    · exact contDiff_const
    · exact contDiff_const
    · exact (phase_smooth g).cos
    · exact (phase_smooth g).sin
  rw [funext (modelX_eq hg)]
  exact contDiff_const.add (((model_radius_smooth hg).comp contDiff_fst).smul he)

private theorem direction_hasDerivAt {f : ℝ → Plane} {t v : ℝ}
    (hf : HasDerivAt (fun u => phase g (f u)) v t) :
    HasDerivAt (fun u => modelDirection g (f u)) (v • modelPerp g (f t)) t := by
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i
  · simpa [modelDirection, modelPerp] using hasDerivAt_const t (0:ℝ)
  · simpa [modelDirection, modelPerp] using hasDerivAt_const t (0:ℝ)
  · simpa [modelDirection, modelPerp, mul_comm] using hf.cos
  · simpa [modelDirection, modelPerp, mul_comm] using hf.sin

/-- At fixed angle only the radius and phase contribute to the derivative. -/
theorem dt_modelX (hg : Admissible g.seed g.speed g.c g.E) (p : Plane) :
    dt (modelX g) p = deriv (radius g) p.1 • modelDirection g p +
      (radius g p.1 * dt (phase g) p) • modelPerp g p := by
  have hline := (hasDerivAt_id' p.1).prodMk (hasDerivAt_const p.1 p.2)
  have hx := ((modelX_smooth hg).differentiable (by simp) p).hasFDerivAt.comp_hasDerivAt p.1 hline
  have hh := ((phase_smooth g).differentiable (by simp) p).hasFDerivAt.comp_hasDerivAt p.1 hline
  have hφ : HasDerivAt (fun t => phase g (t,p.2)) (dt (phase g) p) p.1 :=
    hh
  have hdir := direction_hasDerivAt (f := fun t => (t,p.2)) hφ
  have hr := ((model_radius_smooth hg).differentiable (by simp) p.1).hasDerivAt
  have h := (hr.fun_smul hdir).const_add (g.c • e₁)
  change HasDerivAt (fun t => modelX g (t,p.2)) (dt (modelX g) p) p.1 at hx
  simp only [modelX_eq hg] at hx
  rw [← smul_smul, add_comm]
  exact hx.unique h

/-- The oscillatory acceleration is parallel to the positive quarter turn. -/
theorem dx_modelX (hg : Admissible g.seed g.speed g.c g.E) (p : Plane) :
    dx (modelX g) p = (radius g p.1 * dx (phase g) p) • modelPerp g p := by
  have hline := (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id' p.2)
  have hx := ((modelX_smooth hg).differentiable (by simp) p).hasFDerivAt.comp_hasDerivAt p.2 hline
  have hh := ((phase_smooth g).differentiable (by simp) p).hasFDerivAt.comp_hasDerivAt p.2 hline
  have hφ : HasDerivAt (fun θ => phase g (p.1,θ)) (dx (phase g) p) p.2 :=
    hh
  have hdir := direction_hasDerivAt (f := fun θ => (p.1,θ)) hφ
  have h := (hdir.const_smul (radius g p.1)).const_add (g.c • e₁)
  change HasDerivAt (fun θ => modelX g (p.1,θ)) (dx (modelX g) p) p.2 at hx
  simp only [modelX_eq hg] at hx
  rw [← smul_smul]
  exact hx.unique h

private theorem reference_plane_zero (hg : Admissible g.seed g.speed g.c g.E) (p : Plane) :
    referenceRows g p 0 2 = 0 ∧ referenceRows g p 0 3 = 0 ∧
    referenceRows g p 1 2 = 0 ∧ referenceRows g p 1 3 = 0 := by
  have hy := Y_planar g.c p.1
  have hd := deriv_Y_planar hg.2.1 hg.2.2.1 p.1
  simp [referenceRows, deriv_seedY g.seed hg.2.1 hg.2.2.1, seedY, hy.1, hy.2, hd.1, hd.2]

theorem modelPerp_unit (g : Geometry) (p : Plane) : dot (modelPerp g p) (modelPerp g p) = 1 := by
  simp [dot, modelPerp, Fin.sum_univ_four, ← sq, sin_sq_add_cos_sq]

theorem modelDirection_unit (g : Geometry) (p : Plane) :
    dot (modelDirection g p) (modelDirection g p) = 1 := by
  simp [dot, modelDirection, Fin.sum_univ_four, ← sq, cos_sq_add_sin_sq]

theorem modelPerp_orthogonal (g : Geometry) (p : Plane) :
    dot (modelPerp g p) (modelDirection g p) = 0 := by
  simp [dot, modelPerp, modelDirection, Fin.sum_univ_four, mul_comm]

private theorem dot_add_right (v w z : V 4) : dot v (w+z) = dot v w + dot v z :=
  dotProduct_add ..
private theorem dot_smul_right (v w : V 4) (r : ℝ) : dot v (r • w) = r * dot v w :=
  dotProduct_smul ..

/-- The transverse unit vector annihilates the first three rows. Its pairing
with the last row is exactly the quantity in (iv-twist-bound). -/
theorem referenceRows_perp (hg : Admissible g.seed g.speed g.c g.E) (p : Plane) :
    dot (modelPerp g p) (referenceRows g p 0) = 0 ∧
    dot (modelPerp g p) (referenceRows g p 1) = 0 ∧
    dot (modelPerp g p) (referenceRows g p 2) = 0 ∧
    dot (modelPerp g p) (referenceRows g p 3) = (radius g p.1 / cosh p.1) * dt (phase g) p := by
  obtain ⟨h₀,h₁,h₂,h₃⟩ := reference_plane_zero hg p
  have hz : dot (modelPerp g p) e₁ = 0 := by simp [dot, Fin.sum_univ_four, modelPerp, e₁]
  refine ⟨?_,?_,?_,?_⟩
  · simp [dot, modelPerp, Fin.sum_univ_four, h₀, h₁]
  · simp [dot, modelPerp, Fin.sum_univ_four, h₂, h₃]
  · change dot (modelPerp g p) ((cosh p.1)⁻¹ • modelX g p) = _
    rw [modelX_eq hg]
    simp only [dot_add_right, dot_smul_right, hz, modelPerp_orthogonal, mul_zero, add_zero]
  · change dot (modelPerp g p) ((cosh p.1)⁻¹ • dt (modelX g) p) = _
    rw [dt_modelX hg]
    simp only [dot_add_right, dot_smul_right, modelPerp_orthogonal, modelPerp_unit,
      mul_zero, mul_one, zero_add]
    ring

/-- Projection of the model acceleration and fourth row onto the rotating frame. -/
theorem modelX_projections (hg : Admissible g.seed g.speed g.c g.E) (p : Plane) :
    dot (modelDirection g p) (modelX g p) = radius g p.1 ∧
    dot (modelDirection g p) (dt (modelX g) p) = deriv (radius g) p.1 ∧
    dot (modelPerp g p) (dt (modelX g) p) = radius g p.1 * dt (phase g) p ∧
    dot (modelDirection g p) (dx (modelX g) p) = 0 ∧
    dot (modelPerp g p) (dx (modelX g) p) = radius g p.1 * dx (phase g) p := by
  have hz : dot (modelDirection g p) e₁ = 0 := by
    simp [dot, Fin.sum_univ_four, modelDirection, e₁]
  have ho : dot (modelDirection g p) (modelPerp g p) = 0 :=
    (dotProduct_comm ..).trans (modelPerp_orthogonal g p)
  simp only [modelX_eq hg, dt_modelX hg, dx_modelX hg, dot_add_right, dot_smul_right,
    hz, ho, modelDirection_unit, modelPerp_unit, modelPerp_orthogonal, mul_zero,
    mul_one, zero_add, add_zero, and_self]

/-- The normal part of X/a has length R/a. The signed area of the normal
block therefore reads off the transverse pairing of the last row. -/
private theorem reference_normal_block (hg : Admissible g.seed g.speed g.c g.E) (p : Plane) :
    referenceRows g p 2 2 * referenceRows g p 3 3 -
      referenceRows g p 2 3 * referenceRows g p 3 2 =
    (radius g p.1 / cosh p.1)^2 * dt (phase g) p := by
  have hu : referenceRows g p 2 =
      (cosh p.1)⁻¹ • (g.c • e₁ + radius g p.1 • modelDirection g p) :=
    congrArg ((cosh p.1)⁻¹ • ·) (modelX_eq hg p)
  calc
    _ = (radius g p.1 / cosh p.1) * dot (modelPerp g p) (referenceRows g p 3) := by
      rw [hu]
      simp [dot, Fin.sum_univ_four, modelDirection, modelPerp, e₁]
      ring
    _ = _ := by rw [(referenceRows_perp hg p).2.2.2]; ring

/-- Exact factorization in the row order Y, aC, X/a, Xₜ/a. -/
theorem referenceRows_det (hg : Admissible g.seed g.speed g.c g.E) (p : Plane) :
    (referenceRows g p).det =
      planeDet (Y g.c p.1) (a p.1 • deriv (Y g.c) p.1) *
        (radius g p.1 / cosh p.1)^2 * dt (phase g) p := by
  obtain ⟨h₀,h₁,h₂,h₃⟩ := reference_plane_zero hg p
  rw [det_blocks _ h₁ h₃ h₀ h₂, reference_normal_block hg p, mul_assoc]
  congr 1

/-- A uniform positive determinant margin, independent of the strip and angle. -/
theorem referenceRows_det_lower (hg : Admissible g.seed g.speed g.c g.E) (p : Plane)
    (ht : (radius g p.1 / cosh p.1) * dt (phase g) p > 3) :
    3/4 * √(1-g.c^2) ≤ |(referenceRows g p).det| := by
  have hr := radius_div_cosh_lower g hg p.1
  have hy := (seed_frame hg.2.1 hg.2.2.1 p.1).2
  have hv := mul_le_mul hy hr (by positivity) (abs_nonneg _)
  have hrpos := div_pos (radius_pos hg p.1) (cosh_pos p.1)
  rw [referenceRows_det hg, sq (radius g p.1 / cosh p.1), ← mul_assoc, mul_assoc _ _ (dt (phase g) p), abs_mul,
    abs_of_pos (lt_trans (by norm_num) ht), abs_mul, abs_of_pos hrpos]
  exact (show 3/4 * √(1-g.c^2) = 1/4 * √(1-g.c^2) * 3 by ring).le.trans
    (mul_le_mul hv ht.le (by norm_num) (by positivity))

end HyperbolicPlane.Profiles.Planar
