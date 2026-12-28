import Manuscript.Planar.Scale

/-! Separation of the last normalized column from the span of the first three, §5. -/

noncomputable section
open Real
open scoped Matrix RealInnerProductSpace

namespace HyperbolicPlane.Profiles.Planar

/-- The row dual to the mixed column, with the determinant left uncleared. -/
def cofactor (q : CramerInput) : V 4 := (observationFrame q).adjugate 3

private theorem dot_toLp (v w : V 4) :
    dot v w = ⟪WithLp.toLp 2 v, WithLp.toLp 2 w⟫ := by
  simp [dot, PiLp.inner_apply, mul_comm]

/-- Adding any combination of the first three columns leaves the pairing with
the last row of the adjugate unchanged, also for singular observations. -/
theorem cofactor_bound (q : CramerInput) (x y z : ℝ) :
    |(observationFrame q).det| ≤ ‖WithLp.toLp 2 (cofactor q)‖ *
      ‖WithLp.toLp 2 (q.1.2.2 + x • q.1.1.1 + y • q.1.2.1 + z • q.1.1.2)‖ := by
  let w := q.1.2.2 + x • q.1.1.1 + y • q.1.2.1 + z • q.1.1.2
  have hpair (i : Fin 4) :
      dot (cofactor q) (![q.1.1.1,q.1.1.2,q.1.2.1,q.1.2.2] i) =
        if i = 3 then (observationFrame q).det else 0 := by
    change ((observationFrame q).adjugate * observationFrame q) 3 i = _
    rw [Matrix.adjugate_mul]
    simp [Matrix.one_apply, eq_comm]
  have hadd (u v : V 4) : dot (cofactor q) (u+v) = dot (cofactor q) u + dot (cofactor q) v :=
    dotProduct_add ..
  have hsm (r : ℝ) (v : V 4) : dot (cofactor q) (r • v) = r * dot (cofactor q) v :=
    dotProduct_smul ..
  have he : dot (cofactor q) w = (observationFrame q).det := by
    have h₀ := hpair 0
    have h₁ := hpair 1
    have h₂ := hpair 2
    have h₃ := hpair 3
    simp at h₀ h₁ h₂ h₃
    simp [w,hadd,hsm,h₀,h₁,h₂,h₃]
  rw [← he,dot_toLp]
  exact abs_real_inner_le_norm _ _

private theorem cofactor_parallel (q : CramerInput) (v : V 4) (r : ℝ)
    (hv : v ᵥ* observationFrame q = ![0,0,0,r]) :
    r • cofactor q = (observationFrame q).det • v := by
  have he := congrArg (fun w => w ᵥ* (observationFrame q).adjugate) hv
  dsimp only at he
  rw [Matrix.vecMul_vecMul,Matrix.mul_adjugate,Matrix.vecMul_smul,Matrix.vecMul_one] at he
  rw [he]
  ext i
  simp [cofactor, Matrix.vecMul, dotProduct, Fin.sum_univ_four]

private theorem model_pairings (g : Geometry) (hg : Admissible g.seed g.speed g.c g.E)
    {a : ℝ} (ha : 0 < a) (p : Plane) :
    modelPerp g p ᵥ* observationFrame (modelDatum g a p) =
      ![0,0,0,(cosh p.1 / a) * ((radius g p.1 / cosh p.1) * dt (phase g) p)] := by
  obtain ⟨h₀,h₁,h₂,h₃⟩ := referenceRows_perp hg p
  have hsm (r : ℝ) (w : V 4) : dot (modelPerp g p) (r • w) = r * dot (modelPerp g p) w :=
    dotProduct_smul ..
  have hc := cosh_pos p.1
  ext i
  fin_cases i
  · exact h₀
  · change dot (modelPerp g p) (a • deriv (seedY g.seed g.c) p.1) = 0
    change dot (modelPerp g p) (cosh p.1 • deriv (seedY g.seed g.c) p.1) = 0 at h₁
    rw [hsm] at h₁
    rw [hsm,(mul_eq_zero.mp h₁).resolve_left hc.ne',mul_zero]
  · change dot (modelPerp g p) (a⁻¹ • modelX g p) = 0
    change dot (modelPerp g p) ((cosh p.1)⁻¹ • modelX g p) = 0 at h₂
    rw [hsm] at h₂
    rw [hsm,(mul_eq_zero.mp h₂).resolve_left (inv_ne_zero hc.ne'),mul_zero]
  · change dot (modelPerp g p) (a⁻¹ • dt (modelX g) p) =
      (cosh p.1 / a) * ((radius g p.1 / cosh p.1) * dt (phase g) p)
    change dot (modelPerp g p) ((cosh p.1)⁻¹ • dt (modelX g) p) = _ at h₃
    rw [← h₃, hsm, hsm]
    field_simp

/-- The reference model has a unit transverse vector, so the cofactor norm
measures the exact separation of the fourth column in the Euclidean metric. -/
theorem model_cofactor_bound (g : Geometry) (hg : Admissible g.seed g.speed g.c g.E)
    {a : ℝ} (ha : 0 < a) (p : Plane)
    (htwist : (radius g p.1 / cosh p.1) * dt (phase g) p > 3) :
    3 * (cosh p.1 / a) * ‖WithLp.toLp 2 (cofactor (modelDatum g a p))‖ ≤
      |(observationFrame (modelDatum g a p)).det| := by
  have hunit : ‖WithLp.toLp 2 (modelPerp g p)‖ = 1 := by
    have hu := modelPerp_unit g p
    rw [dot_toLp, real_inner_self_eq_norm_sq] at hu
    nlinarith [norm_nonneg (WithLp.toLp 2 (modelPerp g p))]
  have he := congrArg (fun v : V 4 => ‖WithLp.toLp 2 v‖)
    (cofactor_parallel _ _ _ (model_pairings g hg ha p))
  have hs := div_pos (cosh_pos p.1) ha
  have ht : 0 < (radius g p.1 / cosh p.1) * dt (phase g) p := by linarith
  simp only [WithLp.toLp_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (mul_pos hs ht),
    hunit, mul_one] at he
  rw [← he, mul_comm (3:ℝ)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left htwist.le hs.le) (norm_nonneg _)

end HyperbolicPlane.Profiles.Planar
