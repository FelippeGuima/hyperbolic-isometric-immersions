import HyperbolicPlane.Profiles
noncomputable section
open scoped Matrix
namespace HyperbolicPlane.Profiles

def gramPair (u v : V 4) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![dot u u, dot u v; dot v u, dot v v]

/-- Pairwise minors give a concrete lower bound on both Gram determinants in §3. -/
theorem gramPair_det (u v : V 4) :
    (gramPair u v).det =
      (u 0*v 1 - u 1*v 0)^2 + (u 0*v 2 - u 2*v 0)^2 + (u 0*v 3 - u 3*v 0)^2 +
      (u 1*v 2 - u 2*v 1)^2 + (u 1*v 3 - u 3*v 1)^2 + (u 2*v 3 - u 3*v 2)^2 := by
  simp [gramPair, Matrix.det_fin_two, dot, Fin.sum_univ_four]
  ring

theorem gramPair_translation_bound (s : Seed) (c t : ℝ) :
    s.b^2 * c^2 ≤ (gramPair (seedY s c t) (c • e₁)).det := by
  rw [gramPair_det]
  simp [seedY, e₁]
  nlinarith [sq_nonneg (c * (seedY s c t 2)), sq_nonneg (c * (seedY s c t 3))]

theorem dualCombination_pairings (u v : V 4) (a b : ℝ) (h : (gramPair u v).det ≠ 0) :
    dot u (dualCombination u v a b) = a ∧ dot v (dualCombination u v a b) = b := by
  let M := gramPair u v
  let w := M⁻¹ *ᵥ ![a,b]
  have hw : M *ᵥ w = ![a,b] := by
    dsimp only [w]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr h), Matrix.one_mulVec]
  have row (z : V 4) : dot z (dualCombination u v a b) =
      dot z u * w 0 + dot z v * w 1 := by
    change dot z ((w 0) • u + (w 1) • v) = _
    simp [dot, Fin.sum_univ_four]
    ring
  constructor
  · rw [row]
    simpa [M, gramPair, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hw 0
  · rw [row]
    simpa [M, gramPair, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hw 1

/-- The actual recursive slow coefficient solves both mean equations, (3.10) and (3.11). -/
theorem nextSlow_pairings (g : Geometry) (a : Coefficients) (i : ℕ) (t : ℝ) (hc : 0 < g.c) :
    2 * dot (seedY g.seed g.c t) (nextSlow g a i t) = -mean (fun θ => ttSum a i (t,θ)) ∧
    dot (g.c • e₁) (nextSlow g a i t) =
      -mean (fun θ => dot (fullX g t θ) (dt (a.U i) (t,θ)) + txSum a i (t,θ)) := by
  have hn : (gramPair (seedY g.seed g.c t) (g.c • e₁)).det ≠ 0 :=
    (lt_of_lt_of_le (mul_pos (sq_pos_of_pos g.seed.b_range.1) (sq_pos_of_pos hc))
      (gramPair_translation_bound g.seed g.c t)).ne'
  obtain ⟨hy, hx⟩ := dualCombination_pairings _ _
    ( -(mean fun θ => ttSum a i (t,θ))/2)
    (-(mean fun θ => dot (fullX g t θ) (dt (a.U i) (t,θ)) + txSum a i (t,θ))) hn
  exact ⟨by unfold nextSlow; rw [hy]; ring, hx⟩

end HyperbolicPlane.Profiles
