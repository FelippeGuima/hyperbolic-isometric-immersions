import HyperbolicPlane.Approximation

/-! The slow curve constants used by the tube are fixed before the truncation in §4. -/
noncomputable section
open scoped ContDiff
namespace HyperbolicPlane.Profiles

/-- The large-frequency slow velocity converges in each derivative order, uniformly on
the whole line. The frequency threshold may depend on the truncation and tolerance. -/
theorem slow_velocity_uniform (g : Geometry) (hg : Admissible g.seed g.speed g.c g.E) (j : ℕ)
    {ε : ℝ} (hε : 0 < ε) (L : ℕ) (hL : 2 ≤ L) :
    ∃ N₀ ≥ 1, ∀ N ≥ N₀, ∀ t, ‖iteratedDeriv j (deriv (slowCurve g.seed g.speed g.c g.E L N)) t -
      iteratedDeriv j (seedY g.seed g.c) t‖ ≤ ε := by
  obtain ⟨B,hB,H⟩ := ((constructed_approximates _ _ _ _ hg L hL).2.slowJet j)
  obtain ⟨n,hn⟩ := exists_nat_gt (B/ε)
  refine ⟨n+1,by omega,fun N hN t => ?_⟩
  have hN' : 1 ≤ N := by omega
  have hn' : (0:ℝ) < N := by exact_mod_cast (zero_lt_one.trans_le hN')
  have hin : (n:ℝ) ≤ N := by exact_mod_cast (show n ≤ N by omega)
  have he := H N hN' t
  let Γ := slowCurve g.seed g.speed g.c g.E L N
  change ‖iteratedDeriv j (deriv Γ - seedY g.seed g.c) t‖ ≤ _ at he
  rw [iteratedDeriv_sub (contDiff_infty.mp (contDiff_infty_iff_deriv.mp (slowCurve_smooth g hg L N)).2 j).contDiffAt
    (contDiff_infty.mp (seedY_smooth _ _) j).contDiffAt] at he
  exact he.trans ((div_le_self (div_nonneg hB.le hn'.le) (one_le_pow₀ (Real.one_le_cosh _))).trans
    ((div_le_iff₀ hn').mpr (by linarith [(div_lt_iff₀ hε).mp hn,mul_le_mul_of_nonneg_left hin hε.le])))

/-- Any prescribed finite order of the slow velocity is uniformly bounded in the tube
after choosing the frequency. Its bound is independent of L. -/
theorem slow_velocity_jet_bound (g : Geometry) (hg : Admissible g.seed g.speed g.c g.E) (j : ℕ) :
    ∃ A > (0:ℝ), ∀ L ≥ 2, ∃ N₀ ≥ 1, ∀ N ≥ N₀, ∀ t,
      ‖iteratedDeriv j (deriv (slowCurve g.seed g.speed g.c g.E L N)) t‖ ≤ A := by
  obtain ⟨A,hA,h⟩ := seedY_jets_bounded g.seed g.c j
  refine ⟨1+A,by linarith,fun L hL => ?_⟩
  obtain ⟨n,hn,H⟩ := slow_velocity_uniform g hg j zero_lt_one L hL
  exact ⟨n,hn,fun N hN t => (norm_le_norm_sub_add _ _).trans (add_le_add (H N hN t) (h t))⟩

private theorem scalar_slope_lower {f : ℝ → ℝ} (hf : Differentiable ℝ f) {b : ℝ} (hb : 0 ≤ b)
    (hl : ∀ t, b ≤ deriv f t) (t u : ℝ) : b*|t-u| ≤ |f t-f u| := by
  have h (x y : ℝ) (hxy : x ≤ y) : b*|y-x| ≤ |f y-f x| := by
    rw [abs_of_nonneg (sub_nonneg.mpr hxy)]
    exact (mul_sub_le_image_sub_of_le_deriv hf hl hxy).trans (le_abs_self _)
  rcases le_total u t with hu | ht
  · exact h u t hu
  · simpa only [abs_sub_comm u t,abs_sub_comm (f u) (f t)] using h t u ht

/-- The second translation coordinate stays uniformly increasing, and the first slow
coordinate is uniformly Lipschitz. These are the global collision estimates on p. 5. -/
theorem tube_slow_slopes (g : Geometry) (hg : Admissible g.seed g.speed g.c g.E) :
    ∃ A > (0:ℝ), ∀ L ≥ 2, ∃ N₀ ≥ 1, ∀ N ≥ N₀, ∀ t u,
    let Γ := slowCurve g.seed g.speed g.c g.E L N
    (g.seed.b/2)*|t-u| ≤ |Γ t 1-Γ u 1| ∧ |Γ t 0-Γ u 0| ≤ A*|t-u| := by
  obtain ⟨A,hA,hB⟩ := slow_velocity_jet_bound g hg 0
  refine ⟨A,hA,fun L hL => ?_⟩
  obtain ⟨n,hn,h⟩ := hB L hL
  obtain ⟨n',hn',h'⟩ := slow_velocity_uniform g hg 0 (half_pos g.seed.b_range.1) L hL
  refine ⟨max n n',hn.trans (le_max_left ..),fun N hN t u => ?_⟩
  let Γ := slowCurve g.seed g.speed g.c g.E L N
  have hΓ := slowCurve_smooth g hg L N
  have H (i : Fin 4) (x : ℝ) : HasDerivAt (fun t => Γ t i) (deriv Γ x i) x :=
    hasDerivAt_pi.mp ((hΓ.differentiable (by simp) x).hasDerivAt) i
  constructor
  · apply scalar_slope_lower (fun x => (H 1 x).differentiableAt) (half_pos g.seed.b_range.1).le
    intro x
    rw [(H 1 x).deriv]
    have hh := h' N ((le_max_right ..).trans hN) x
    simp only [iteratedDeriv_zero] at hh
    have he := (norm_le_pi_norm (deriv Γ x-seedY g.seed g.c x) 1).trans hh
    change |deriv Γ x 1-g.seed.b| ≤ g.seed.b/2 at he
    linarith [(abs_le.mp he).1]
  · apply (lipschitzWith_of_nnnorm_deriv_le (C := ⟨A,hA.le⟩) (fun x => (H 0 x).differentiableAt) ?_).dist_le_mul t u
    intro x
    change |deriv (fun t => Γ t 0) x| ≤ A
    rw [(H 0 x).deriv]
    exact (norm_le_pi_norm (deriv Γ x) 0).trans (by simpa using h N ((le_max_left ..).trans hN) x)

end HyperbolicPlane.Profiles
