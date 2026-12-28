import HyperbolicPlane.ScaledMetricError

/-! The estimate (5.5) for derivatives of the actual metric in (t,y) coordinates. -/
noncomputable section
namespace HyperbolicPlane.Profiles

def physicalMetricError (s : Seed) (c : ℝ) (F : Surface) (cell : Cell) (i : Fin 3) (p : Plane) : ℝ :=
  let ac := Real.cosh (cellMidpoint cell)
  metricEntries (physicalPullback ac⁻¹ F) p i - ac⁻¹^i.val * target s c (p.1,ac⁻¹*p.2) i

theorem metricError_on_fastCoordinates (s : Seed) (c : ℝ) (F : Surface) {N : ℕ} (hN : 1 ≤ N)
    (cell : Cell) (i : Fin 3) :
    let k : ℝ := N*(multiplier cell : ℝ)
    let ac := Real.cosh (cellMidpoint cell)
    physicalPullback (ac/k) (physicalMetricError s c F cell i) = scaledMetricError s c F N cell i := by
  funext p
  let ac := Real.cosh (cellMidpoint cell)
  let k : ℝ := N*(multiplier cell : ℝ)
  have ha : 0 < ac := Real.cosh_pos _
  have hk : 0 < k := mul_pos (by exact_mod_cast (zero_lt_one.trans_le hN)) (by exact_mod_cast multiplier_pos cell)
  rw [scaledMetricError_eq s c F hN]
  change _ - ac⁻¹^i.val * target s c (p.1,ac⁻¹*(ac/k*p.2)) i = _ - _
  rw [show ac⁻¹*(ac/k*p.2)=k⁻¹*p.2 by field_simp]

private theorem mixedD_physicalPullback {b : ℝ} (hb : 0 < b) (f : Plane → ℝ) (j h : ℕ) :
    mixedD j h (physicalPullback b f) = b^h • physicalPullback b (mixedD j h f) := by
  simpa only [one_smul,one_mul] using mixedD_scaledPullback hb 1 f j h

private theorem mixedD_smul (d : ℝ) (f : Plane → ℝ) (j h : ℕ) :
    mixedD j h (d • f) = d • mixedD j h f := by
  have e (f' : Plane → ℝ) : physicalPullback 1 f' = f' := by funext p; simp [physicalPullback]
  simpa only [e,one_pow,mul_one] using mixedD_scaledPullback zero_lt_one d f j h

/-- The additional profile derivatives are taken after the physical y derivatives.
Multiplying by ε⁻ʰ gives exactly the physical derivative even at a cell boundary. -/
theorem physical_metric_derivatives (s : Seed) (c : ℝ) (F : Surface) {N : ℕ} (hN : 1 ≤ N)
    (cell : Cell) (i : Fin 3) (j r h : ℕ) :
    let k : ℝ := N*(multiplier cell : ℝ)
    let ac := Real.cosh (cellMidpoint cell)
    mixedD j r (physicalPullback (ac/k) (mixedD 0 h (physicalMetricError s c F cell i))) =
      ((k/ac)^h) • mixedD j (r+h) (scaledMetricError s c F N cell i) := by
  let f := physicalMetricError s c F cell i
  let ac := Real.cosh (cellMidpoint cell)
  let k : ℝ := N*(multiplier cell : ℝ)
  have hk : 0 < k := mul_pos (by exact_mod_cast (zero_lt_one.trans_le hN)) (by exact_mod_cast multiplier_pos cell)
  have ha : 0 < ac := Real.cosh_pos _
  have he := mixedD_physicalPullback (div_pos ha hk) f 0 h
  have he' : physicalPullback (ac/k) (mixedD 0 h f) = (k/ac)^h • mixedD 0 h (physicalPullback (ac/k) f) := by
    rw [he,smul_smul,← mul_pow]
    simp [ha.ne',hk.ne']
  have hh (v : Plane → ℝ) : mixedD j r (mixedD 0 h v) = mixedD j (r+h) v := by
    simp only [mixedD,Function.iterate_zero_apply,Function.iterate_add_apply]
  change mixedD j r (physicalPullback (ac/k) (mixedD 0 h f)) = _
  rw [he',mixedD_smul,hh,show physicalPullback (ac/k) f = _ from metricError_on_fastCoordinates s c F hN cell i]
  
/-- Uniform C² convergence on every cell at L≥4. Any fixed number of profile
derivatives may follow the physical derivatives, as required for the Christoffel symbols. -/
theorem physical_metric_error_uniform {s : Seed} {c : ℝ} {A : Approximation} {L : ℕ}
    (hb : Bounds s c A L) (hL : 4 ≤ L) (j r h : ℕ) (hh : h ≤ 2) :
    ∃ C > (0:ℝ), ∀ (N : ℕ), N ≥ 1 → ∀ cell (p : Plane) i, belongs cell p.1 →
      let k : ℝ := N*(multiplier cell : ℝ)
      let ac := Real.cosh (cellMidpoint cell)
      |mixedD j r (physicalPullback (ac/k) (mixedD 0 h (physicalMetricError s c (A.F L N) cell i))) p| ≤ C/N^2 := by
  obtain ⟨K,hK,H⟩ := scaledMetricError_physicalJets hb j r h hh
  refine ⟨K,hK,fun N hN cell p i ht => ?_⟩
  let ac := Real.cosh (cellMidpoint cell)
  let k : ℝ := N*(multiplier cell : ℝ)
  have hn : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hk : 0 < k := mul_pos (zero_lt_one.trans_le hn) (by exact_mod_cast multiplier_pos cell)
  have ha : 0 < ac := Real.cosh_pos _
  dsimp only
  rw [physical_metric_derivatives s c (A.F L N) hN cell i j r h,Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (k/ac)^h)]
  apply (H N hN cell p i ht).trans
  have h₁ := zpow_le_zpow_right₀ hn (show 2-(L:ℤ) ≤ -2 by omega)
  have h₂ := zpow_le_zpow_right₀ (Real.one_le_cosh p.1) (show 16-5*(L:ℤ) ≤ 0 by omega)
  rw [show (-2:ℤ) = -(2:ℕ) by decide,zpow_neg,zpow_natCast] at h₁
  rw [zpow_zero] at h₂
  simpa only [mul_one,div_eq_mul_inv] using mul_le_mul (mul_le_mul_of_nonneg_left h₁ hK.le) h₂
    (zpow_nonneg (Real.cosh_pos _).le _) (by positivity)

/-- A uniform bound at the physical point (t,y), with the same threshold on a whole
closed cell. Arbitrarily high t order is permitted; the y order is at most two. -/
theorem physical_metric_entries_close {s : Seed} {c : ℝ} {A : Approximation} {L : ℕ}
    (hb : Bounds s c A L) (hL : 4 ≤ L) (j h : ℕ) (hh : h ≤ 2) :
    ∃ C > (0:ℝ), ∀ (N : ℕ), N ≥ 1 → ∀ cell (p : Plane) i, belongs cell p.1 →
      |mixedD j h (physicalMetricError s c (A.F L N) cell i) p| ≤ C/N^2 := by
  obtain ⟨C,hC,H⟩ := physical_metric_error_uniform hb hL j 0 h hh
  refine ⟨C,hC,fun N hN cell p i ht => ?_⟩
  let ac := Real.cosh (cellMidpoint cell)
  let k : ℝ := N*(multiplier cell : ℝ)
  have hn : (0:ℝ) < N := by exact_mod_cast (zero_lt_one.trans_le hN)
  have hk : 0 < k := mul_pos hn (by exact_mod_cast multiplier_pos cell)
  have ha : 0 < ac := Real.cosh_pos _
  let f := physicalMetricError s c (A.F L N) cell i
  let q : Plane := (p.1,(k/ac)*p.2)
  have he := H N hN cell q i ht
  change |mixedD j 0 (physicalPullback (ac/k) (mixedD 0 h f)) q| ≤ _ at he
  rw [mixedD_physicalPullback (div_pos ha hk),pow_zero,one_smul] at he
  have heq : (q.1,ac/k*q.2) = p := by
    apply Prod.ext
    · rfl
    · change ac/k*(k/ac*p.2) = p.2
      field_simp
  simpa only [physicalPullback,heq,mixedD,Function.iterate_zero_apply] using he

end HyperbolicPlane.Profiles
