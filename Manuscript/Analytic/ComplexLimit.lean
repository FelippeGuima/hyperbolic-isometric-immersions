import HyperbolicPlane.NewtonInduction

/-! §6. Local uniform convergence of the full first differential on the complex tube. -/

noncomputable section
open Set Filter Metric
open scoped Topology
namespace HyperbolicPlane

/-- Cauchy's inequality on every complex line through the center, in operator norm. -/
private theorem linear_cauchy {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] {u : X → Y} {z : X}
    {R M : ℝ} (hR : 0 < R) (hM : 0 ≤ M)
    (hu : ∀ w ∈ closedBall z R, DifferentiableAt ℂ u w)
    (hb : ∀ w ∈ closedBall z R, ‖u w‖ ≤ M) :
    ‖fderiv ℂ u z‖ ≤ M/R := by
  refine ContinuousLinearMap.opNorm_le_of_unit_norm (div_nonneg hM hR.le) ?_
  intro v hv
  let g (w : ℂ) := z + w • v
  have hg (w : ℂ) : HasDerivAt g v w := by
    simpa [g] using (((hasDerivAt_id w).smul_const v).const_add z)
  have hmem (w : ℂ) (hw : w ∈ closedBall 0 R) : g w ∈ closedBall z R := by
    simpa [mem_closedBall, dist_eq_norm, g, norm_smul, hv] using hw
  have hd : DifferentiableOn ℂ (u ∘ g) (closedBall 0 R) := fun w hw =>
    ((hu _ (hmem w hw)).comp w (hg w).differentiableAt).differentiableWithinAt
  have hc := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hR
    (hd.diffContOnCl_ball Subset.rfl) (fun w hw => hb _ (hmem w (sphere_subset_closedBall hw)))
  have h0 : z = g 0 := by simp [g]
  rwa [((hu z (mem_closedBall_self hR.le)).hasFDerivAt.comp_hasDerivAt_of_eq 0 (hg 0) h0).deriv] at hc

/-- A single neighborhood works for all directions and all target components. -/
theorem complex_fderiv_locally_uniform {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] {U : Set X} (hU : IsOpen U)
    {u : ℕ → X → Y} {v : X → Y} (hu : ∀ n, AnalyticOnNhd ℂ (u n) U)
    (hv : AnalyticOnNhd ℂ v U) (h : TendstoUniformlyOn u v atTop U) :
    TendstoLocallyUniformlyOn (fun n => fderiv ℂ (u n)) (fderiv ℂ v) atTop U := by
  rw [Metric.tendstoLocallyUniformlyOn_iff]
  intro ε hε x hx
  obtain ⟨r,hr,hsub⟩ := Metric.isOpen_iff.mp hU x hx
  let R := r/2
  have hR : 0 < R := half_pos hr
  refine ⟨ball x R, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x hR), ?_⟩
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp h (ε/2*R) (by positivity)] with n hn z hz
  have inner : closedBall z R ⊆ U := by
    intro w hw
    apply hsub
    apply (dist_triangle w z x).trans_lt
    exact (add_lt_add_of_le_of_lt (mem_closedBall.mp hw) (mem_ball.mp hz)).trans_eq (add_halves _)
  have hzU := inner (mem_closedBall_self hR.le)
  rw [dist_eq_norm, ← fderiv_sub (hv z hzU).differentiableAt (hu n z hzU).differentiableAt]
  refine (linear_cauchy hR (M := ε/2*R) (by positivity) ?_ ?_).trans_lt ?_
  · exact fun w hw => ((hv w (inner hw)).sub (hu n w (inner hw))).differentiableAt
  · exact fun w hw => by simpa only [dist_eq_norm,Pi.sub_apply] using (hn w (inner hw)).le
  · rw [mul_div_cancel_right₀ _ hR.ne']
    exact half_lt_self hε

/-- The summability estimate used by Newton's iteration gives a uniform vector-valued
limit and locally uniform convergence in operator norm of its derivatives. -/
theorem newton_complex_limit {U : Set (ℂ × ℂ)} (hU : IsOpen U)
    (f : ℕ → ℂ × ℂ → Fin 4 → ℂ) (hf : ∀ n, AnalyticOnNhd ℂ (f n) U)
    {c : ℕ → ℝ} (hc : Summable c)
    (hinc : ∀ n z, z ∈ U → ∀ i, ‖f (n+1) z i - f n z i‖ ≤ c n) :
    ∃ V : ℂ × ℂ → Fin 4 → ℂ, AnalyticOnNhd ℂ V U ∧ TendstoUniformlyOn f V atTop U ∧
      TendstoLocallyUniformlyOn (fun n => fderiv ℂ (f n)) (fderiv ℂ V) atTop U := by
  choose v conv using fun i : Fin 4 => newton_limit_of_increments (u := fun n z => f n z i) hc
    (fun n z hz => hinc n z hz i)
  let V (z : ℂ × ℂ) (i : Fin 4) := v i z
  have hV : AnalyticOnNhd ℂ V U := fun z hz => AnalyticAt.pi fun i =>
    (newton_uniform_limit (u := fun n z => f n z i) hU
      (fun n w hw => analyticAt_pi_iff.mp (hf n w hw) i) (conv i)).1 z hz
  have h : TendstoUniformlyOn f V atTop U := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have hall : ∀ᶠ n : ℕ in atTop, ∀ i, ∀ z ∈ U, dist (v i z) (f n z i) < ε :=
      eventually_all.mpr fun i => Metric.tendstoUniformlyOn_iff.mp (conv i) ε hε
    filter_upwards [hall] with n hn z hz
    rw [dist_eq_norm, pi_norm_lt_iff hε]
    exact fun i => by simpa only [dist_eq_norm,Pi.sub_apply,V] using hn i z hz
  exact ⟨V, hV, h, complex_fderiv_locally_uniform hU hf hV h⟩

/-- The same holomorphic limit has the real isometric trace in the Newton theorem. -/
theorem newton_complex_metric_limit {U : Set (ℂ × ℂ)} (hU : IsOpen U)
    (hreal : ∀ p, realPlaneInclusion p ∈ U)
    (f : ℕ → ℂ × ℂ → Fin 4 → ℂ) (g : Tensor) (G : ℂ × ℂ → SymEntries ℂ)
    (eg : ∀ p k, (g p k : ℂ) = G (realPlaneInclusion p) k)
    (hf : ∀ n, AnalyticOnNhd ℂ (f n) U)
    (hr : ∀ n, ∃ F : Surface, ∀ p i, (F p i : ℂ) = f n (realPlaneInclusion p) i)
    {c : ℕ → ℝ} (hc : Summable c)
    (hinc : ∀ n z, z ∈ U → ∀ i, ‖f (n+1) z i - f n z i‖ ≤ c n)
    (hdef : ∀ p k, Tendsto (fun n => (G-complexMetricEntries (f n)) (realPlaneInclusion p) k)
        atTop (𝓝 0)) :
    ∃ V : ℂ × ℂ → Fin 4 → ℂ, AnalyticOnNhd ℂ V U ∧ TendstoUniformlyOn f V atTop U ∧
      TendstoLocallyUniformlyOn (fun n => fderiv ℂ (f n)) (fderiv ℂ V) atTop U ∧
      ∃ F : Surface, (∀ p i, (F p i : ℂ) = V (realPlaneInclusion p) i) ∧
        (∀ p, AnalyticAt ℝ F p) ∧ metricEntries F = g := by
  obtain ⟨V,hV,hv,hd⟩ := newton_complex_limit hU f hf hc hinc
  obtain ⟨F,hF,hm,hf',_⟩ := newton_metric_limit hU hreal f g G eg hf hr hc hinc hdef
  refine ⟨V,hV,hv,hd,F,fun p i => ?_,hF,hm⟩
  exact tendsto_nhds_unique (hf' p i) (tendsto_pi_nhds.mp (hv.tendsto_at (hreal p)) i)

end HyperbolicPlane
