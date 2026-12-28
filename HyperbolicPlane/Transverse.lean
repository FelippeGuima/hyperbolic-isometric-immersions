import HyperbolicPlane.TubeDisplacement

namespace HyperbolicPlane.Profiles

/-- For a fixed truncation, the two transverse coordinates of the approximate
embedding differ from those of the translating curve by at most K/N.
The horizontal translation has zero component in either coordinate. -/
theorem transverse_bound (g : Geometry) (hg : Admissible g.seed g.speed g.c g.E)
    (L : ℕ) (hL : 2 ≤ L) :
    ∃ K > (0 : ℝ), ∀ N ≥ 1, ∀ p : Plane, ∀ i : Fin 4, (i = 2 ∨ i = 3) →
      |(constructed g.seed g.speed g.c g.E).F L N p i - gamma g.seed g.c p.1 i| ≤ K / N := by
  obtain ⟨A, hA, hslow⟩ := (constructed_approximates _ _ _ _ hg L hL).2.slowPosition
  obtain ⟨B, hB, hfirst⟩ := firstWave_bounds g hg
  obtain ⟨C, hC, hhigher⟩ := higherWave_bounds g hg L
  refine ⟨A + B + C, by positivity, ?_⟩
  intro N hN p i hi
  have he : e₁ i = 0 := by rcases hi with rfl | rfl <;> rfl
  let y := slowCurve g.seed g.speed g.c g.E L N p.1
  let z := gamma g.seed g.c p.1
  let u := firstWave g N p
  let v := oscillationTail g L N 2 p
  have ha : |y i - z i| ≤ A / N :=
    (norm_le_pi_norm (y - z) i).trans (hslow N hN p.1)
  have hb : |u i| ≤ B / N :=
    (norm_le_pi_norm u i).trans ((hfirst N hN p).1.trans
      (div_le_self (by positivity) (Real.one_le_cosh _)))
  have hv : ‖v‖ ≤ C / N / Real.cosh p.1 ^ 2 :=
    (le_add_of_nonneg_right (norm_nonneg _)).trans (hhigher N hN p)
  have hc : |v i| ≤ C / N :=
    (norm_le_pi_norm v i).trans (hv.trans
      (div_le_self (by positivity) (one_le_pow₀ (Real.one_le_cosh _))))
  rw [tube_position_split g hg L N (by omega), tubeChart_parameter g hg,
    ← firstWave_eq g L, add_div, add_div]
  change |y i + g.c * p.2 * e₁ i + u i + v i - z i| ≤ _
  rw [he, mul_zero, add_zero, show y i + u i + v i - z i = (y i - z i) + u i + v i by abel]
  exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ha hb)) hc)

end HyperbolicPlane.Profiles
