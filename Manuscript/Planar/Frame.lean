import Manuscript.Planar.Data

/-! The fixed orthogonal complement and the two two-dimensional linear systems
on the curve plane, §§3.1–3.2. -/
noncomputable section
open scoped Matrix ContDiff
namespace HyperbolicPlane.Profiles.Planar
open IndependentApproximation (Y q a p ρ)

variable {s : Seed} {c Ω : ℝ}

theorem seedY_smooth (s : Seed) (hc : 0 < c) (hc1 : c < 1) :
    ContDiff ℝ ∞ (seedY s c) :=
  contDiff_pi.mpr fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp (IndependentApproximation.contDiff_Y hc hc1)

theorem deriv_seedY (s : Seed) (hc : 0 < c) (hc1 : c < 1) (t : ℝ) (i : Fin 4) :
    deriv (seedY s c) t i = deriv (Y c) t i := by
  rw [IndependentApproximation.deriv_Y_coord hc hc1]
  exact (hasDerivAt_pi.mp (((seedY_smooth s hc hc1).differentiable (by simp) t).hasDerivAt) i).deriv.symm

theorem normalFrame_parallel (s : Seed) (hc : 0 < c) (hc1 : c < 1) :
    ParallelFrame s c normalFrame := by
  refine ⟨fun _ => contDiff_const, fun t i j => ?_⟩
  have hy := IndependentApproximation.Y_planar c t
  have hd := IndependentApproximation.deriv_Y_planar hc hc1 t
  have hz : deriv (fun u => normalFrame u j) t = 0 := deriv_const t _
  rw [hz]
  fin_cases i <;> fin_cases j <;>
    simp [dot, Fin.sum_univ_four, normalFrame, deriv_seedY s hc hc1, seedY, hy.1, hy.2, hd.1, hd.2]

theorem admissible (s : Seed) (hΩ : 0 < Ω) (hc : 0 < c) (hc1 : c < 1) :
    Admissible s Ω c normalFrame := ⟨hΩ, hc, hc1, normalFrame_parallel s hc hc1, rfl⟩

theorem seedY_self (s : Seed) (hc : 0 < c) (hc1 : c < 1) (t : ℝ) :
    dot (seedY s c t) (seedY s c t) = 1 + (c * p c t)^2 / Real.cosh t^2 := by
  change _ = 1 + (c * p c t)^2 / a t^2
  rw [← IndependentApproximation.seed_speed hc hc1 t, ← real_inner_self_eq_norm_sq]
  simp [dot, seedY, PiLp.inner_apply]

theorem gramPair_translation_bound (s : Seed) (hc : 0 < c) (hc1 : c < 1) (t : ℝ) :
    (1 / 2 : ℝ) * c^2 ≤ (gramPair (seedY s c t) (c • e₁)).det := by
  rw [gramPair_det]
  refine le_trans ?_ (show (seedY s c t 0 * (c • e₁) 1 - seedY s c t 1 * (c • e₁) 0)^2 ≤ _
    from by
      repeat' apply le_add_of_le_of_nonneg _ (sq_nonneg _)
      exact le_rfl)
  simpa [e₁,seedY,mul_pow] using
    mul_le_mul_of_nonneg_right (IndependentApproximation.q_sq_lower hc hc1 t) (sq_nonneg c)

theorem seedCurvatureGram_ne (s : Seed) (hc : 0 < c) (hc1 : c < 1) (t : ℝ) :
    (gramPair (seedY s c t) (deriv (seedY s c) t)).det ≠ 0 := by
  have ha := IndependentApproximation.a_pos t
  have hq := IndependentApproximation.q_pos hc hc1 t
  rw [gramPair_det]
  apply ne_of_gt
  repeat' apply add_pos_of_pos_of_nonneg _ (sq_nonneg _)
  rw [deriv_seedY s hc hc1, deriv_seedY s hc hc1]
  change 0 < IndependentApproximation.planeDet (Y c t) (deriv (Y c) t) ^ 2
  rw [IndependentApproximation.seed_det hc hc1]
  exact sq_pos_of_ne_zero (neg_ne_zero.mpr (by positivity))

theorem projectedV_zero {g : Geometry} (hg : Admissible g.seed g.speed g.c g.E) (t : ℝ) :
    projectedV g t = 0 := by
  simp [projectedV, hg.2.2.2.2, coordinates, dot, Fin.sum_univ_four, liftVec, normalFrame, e₁]

theorem splitD_eq {g : Geometry} (hg : Admissible g.seed g.speed g.c g.E) (t : ℝ) :
    splitD g t = g.c • e₁ := by rw [splitD, projectedV_zero hg, sub_zero]

theorem radius_eq {g : Geometry} (hg : Admissible g.seed g.speed g.c g.E) (t : ℝ) :
    radius g t = Real.sqrt (Real.cosh t ^ 2 - g.c ^ 2) := by
  simp [radius, splitD_eq hg, dot, e₁, Fin.sum_univ_four, sq]

theorem radius_pos {g : Geometry} (hg : Admissible g.seed g.speed g.c g.E) (t : ℝ) :
    0 < radius g t := by
  rw [radius_eq hg]
  exact Real.sqrt_pos.mpr (IndependentApproximation.seed_defect_pos hg.2.1 hg.2.2.1 t)

/-- The actual recursive slow coefficient solves both mean equations, (3.10) and (3.11). -/
theorem nextSlow_pairings (g : Geometry) (a : Coefficients) (i : ℕ) (t : ℝ) (hc : 0 < g.c) (hc1 : g.c < 1) :
    2 * dot (seedY g.seed g.c t) (nextSlow g a i t) = -mean (fun θ => ttSum a i (t,θ)) ∧
    dot (g.c • e₁) (nextSlow g a i t) =
      -mean (fun θ => dot (fullX g t θ) (dt (a.U i) (t,θ)) + txSum a i (t,θ)) := by
  have hn : (gramPair (seedY g.seed g.c t) (g.c • e₁)).det ≠ 0 :=
    (lt_of_lt_of_le (mul_pos (by norm_num : (0:ℝ) < 1/2) (sq_pos_of_pos hc))
      (gramPair_translation_bound g.seed hc hc1 t)).ne'
  obtain ⟨hy, hx⟩ := dualCombination_pairings _ _
    ( -(mean fun θ => ttSum a i (t,θ))/2)
    (-(mean fun θ => dot (fullX g t θ) (dt (a.U i) (t,θ)) + txSum a i (t,θ))) hn
  exact ⟨by unfold nextSlow; rw [hy]; ring, hx⟩

end HyperbolicPlane.Profiles.Planar
