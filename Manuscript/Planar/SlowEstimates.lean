import Manuscript.Planar.ConstructedExpansion
import HyperbolicPlane.CellDerivatives

/-! The slow-curve bounds (3.9) from the slow coefficient estimates (3.7). -/
noncomputable section
open scoped ContDiff Interval
open Set MeasureTheory
namespace HyperbolicPlane.Profiles.Planar
open CollarRecursion

theorem slow_frequency_factor {N i : ℕ} (hN : 1 ≤ N) (hi : 1 ≤ i)
    (cell : Cell) {t : ℝ} (ht : belongs cell t) :
    (inverseFrequency N cell)^i * Real.cosh t^(3*i-1) ≤ (4:ℝ)^i / N / Real.cosh t^6 := by
  let a := Real.cosh t
  have ha : 1 ≤ a := Real.one_le_cosh t
  have hap : 0 < a := Real.cosh_pos t
  have hn : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hn' : 0 < (N:ℝ) := zero_lt_one.trans_le hn
  have hd : 0 < (multiplier cell : ℝ) := by exact_mod_cast multiplier_pos cell
  have hz : 0 ≤ inverseFrequency N cell := by unfold inverseFrequency; positivity
  have hbase : inverseFrequency N cell * a^8 ≤ 4 / (N:ℝ) := by
    rw [inverseFrequency,Nat.cast_mul,← div_eq_inv_mul]
    apply (div_le_div_iff₀ (mul_pos hn' hd) hn').2
    have := (cell_frequency_bounds cell t ht).1
    dsimp [a]; nlinarith [mul_le_mul_of_nonneg_right this hn'.le]
  apply (le_div_iff₀ (pow_pos hap 6)).2
  calc
    _ = (inverseFrequency N cell)^i * a^(3*i-1+6) := by rw [pow_add]; ring
    _ ≤ (inverseFrequency N cell)^i * a^(8*i) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ha (by omega)) (pow_nonneg hz i)
    _ = (inverseFrequency N cell * a^8)^i := by rw [pow_mul,mul_pow]
    _ ≤ (4/(N:ℝ))^i := pow_le_pow_left₀ (mul_nonneg hz (pow_nonneg hap.le _)) hbase i
    _ ≤ (4:ℝ)^i/N := by
      rw [div_pow]
      exact div_le_div_of_nonneg_left (by positivity) hn'
        (by simpa using pow_le_pow_right₀ hn hi)

private theorem iteratedDeriv_on_cell {f g : ℝ → V 4} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (cell : Cell) (he : ∀ t, belongs cell t → f t = g t) (j : ℕ) {t : ℝ} (ht : belongs cell t) :
    iteratedDeriv j f t = iteratedDeriv j g t := by
  obtain ⟨a,b,hab,hI⟩ := cell_closed_interval cell
  have he' : EqOn f g (Icc a b) := fun s hs => he s ((hI s).2 hs)
  have hm := (hI t).1 ht
  rw [← iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hab) (contDiff_infty.mp hf j).contDiffAt hm,
    ← iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hab) (contDiff_infty.mp hg j).contDiffAt hm]
  exact iteratedDerivWithin_congr he' hm

private theorem iteratedDeriv_finSum (S : Finset ℕ) (f : ℕ → ℝ → V 4)
    (hf : ∀ i, ContDiff ℝ ∞ (f i)) (j : ℕ) (t : ℝ) :
    iteratedDeriv j (fun t => ∑ i ∈ S, f i t) t = ∑ i ∈ S, iteratedDeriv j (f i) t := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    have hz : iteratedDeriv j (fun _ : ℝ => (0 : V 4)) = 0 := by
      induction j with
      | zero => rfl
      | succ j ih => rw [iteratedDeriv_succ,ih]; exact funext fun _ => deriv_const ..
    rw [hz]; rfl
  | insert a S ha ih =>
    have H : ContDiff ℝ ∞ (fun t => ∑ i ∈ S, f i t) := ContDiff.sum fun i _ => hf i
    simp only [Finset.sum_insert ha]
    change iteratedDeriv j (f a + fun t => ∑ i ∈ S, f i t) t = _
    rw [iteratedDeriv_add (contDiff_infty.mp (hf a) j).contDiffAt (contDiff_infty.mp H j).contDiffAt, ih]

/-- A fixed slow derivative estimate follows from the same order of profile estimate;
the frequency constant is independent of the cell and the closed endpoint chosen. -/
theorem slow_jet_of_means (g : Geometry) (hg : Admissible g.seed g.speed g.c g.E)
    (L j : ℕ) {C : ℝ} (hC : 0 < C)
    (hmean : ∀ cell i, i ∈ Finset.Icc 1 L → ∀ t, belongs cell t →
      ‖iteratedDeriv j ((coefficients (inCell g cell) L).m i) t‖ ≤ C * Real.cosh t^(3*i-1)) :
    ∃ B > (0:ℝ), ∀ N ≥ 1, ∀ t : ℝ,
      ‖iteratedDeriv j (fun u => deriv (slowCurve g.seed g.speed g.c g.E L N) u - seedY g.seed g.c u) t‖
        ≤ B / N / Real.cosh t^6 := by
  let S := Finset.Icc 1 L
  let B := ∑ i ∈ S, C*4^i
  have hB : 0 ≤ B := Finset.sum_nonneg fun i _ => mul_nonneg hC.le (by positivity)
  refine ⟨B+1,by linarith,fun N hN t => ?_⟩
  let c := cellAt t
  let G := inCell g c
  let z := inverseFrequency N c
  have hz : 0 ≤ z := by unfold z inverseFrequency; positivity
  have ht := cellAt_spec t
  let D := fun u => deriv (slowCurve g.seed g.speed g.c g.E L N) u - seedY g.seed g.c u
  have hD : ContDiff ℝ ∞ D :=
    (contDiff_infty_iff_deriv.mp (slowCurve_smooth g hg L N)).2.sub (seedY_smooth _ hg.2.1 hg.2.2.1)
  let f := fun i => z^i • (coefficients G L).m i
  have hf (i : ℕ) : ContDiff ℝ ∞ (f i) := contDiff_const.smul ((coefficients_regular (g := G) hg L).slow i)
  have he (u : ℝ) (hu : belongs c u) : D u = ∑ i ∈ S, f i u := by
    change deriv (slowCurve g.seed g.speed g.c g.E L N) u - seedY g.seed g.c u = _
    rw [show deriv (slowCurve g.seed g.speed g.c g.E L N) u = _ from
      (constructed_expansion g.seed g.speed g.c g.E hg L N).slowVelocity c u hu, add_sub_cancel_left]
    rfl
  change ‖iteratedDeriv j D t‖ ≤ _
  rw [iteratedDeriv_on_cell hD (ContDiff.sum fun i _ => hf i) c he j ht, iteratedDeriv_finSum S f hf]
  calc
    _ ≤ ∑ i ∈ S, ‖iteratedDeriv j (f i) t‖ := norm_sum_le _ _
    _ ≤ ∑ i ∈ S, (C * 4^i) / N / Real.cosh t^6 := by
      apply Finset.sum_le_sum
      intro i hi
      have hfac := slow_frequency_factor hN (Finset.mem_Icc.mp hi).1 c ht
      change ‖iteratedDeriv j (z^i • (coefficients G L).m i) t‖ ≤ _
      rw [iteratedDeriv_const_smul (contDiff_infty.mp ((coefficients_regular (g := G) hg L).slow i) j).contDiffAt,norm_smul,
        Real.norm_eq_abs,abs_of_nonneg (pow_nonneg hz _)]
      calc
        _ ≤ z^i * (C * Real.cosh t^(3*i-1)) := mul_le_mul_of_nonneg_left (hmean c i hi t ht) (pow_nonneg hz i)
        _ = C * (z^i * Real.cosh t^(3*i-1)) := by ring
        _ ≤ C * ((4:ℝ)^i / N / Real.cosh t^6) := mul_le_mul_of_nonneg_left hfac hC.le
        _ = _ := by ring
    _ ≤ _ := by
      rw [← Finset.sum_div, ← Finset.sum_div]
      gcongr; linarith

private theorem one_add_sq_le_cosh_six (t : ℝ) : 1+t^2 ≤ Real.cosh t^6 := by
  have h := Real.self_le_sinh_iff.mpr (abs_nonneg t)
  rw [← Real.abs_sinh] at h
  have hs := pow_le_pow_left₀ (abs_nonneg t) h 2
  simp only [sq_abs] at hs
  have hc := Real.cosh_sq_sub_sinh_sq t
  exact (show 1+t^2 ≤ Real.cosh t^2 by linarith).trans
    (pow_le_pow_right₀ (Real.one_le_cosh t) (by norm_num : 2 ≤ 6))

/-- The integrable a⁻⁶ slow-velocity error gives a uniform position error on both half-lines. -/
theorem slow_displacement_bound {f f' : ℝ → V 4} (hf : ∀ t, HasDerivAt f (f' t) t)
    (hc : Continuous f') {M : ℝ} (hM : 0 ≤ M) (hd : ∀ t, ‖f' t‖ ≤ M/Real.cosh t^6) (t : ℝ) :
    ‖f t - f 0‖ ≤ M * (Real.pi/2) := by
  have hv : Continuous (fun u : ℝ => 1/(1+u^2)) :=
    continuous_const.div (continuous_const.add (continuous_id.pow 2)) (fun u => by positivity)
  have hbound (u : ℝ) : ‖f' u‖ ≤ M * (1/(1+u^2)) := by
    rw [← div_eq_mul_one_div]
    exact (hd u).trans (div_le_div_of_nonneg_left hM (by positivity) (one_add_sq_le_cosh_six u))
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hf u) (hc.intervalIntegrable ..)]
  calc
    _ ≤ |∫ u in (0:ℝ)..t, M * (1/(1+u^2))| :=
      intervalIntegral.norm_integral_le_abs_of_norm_le (Filter.Eventually.of_forall hbound)
        ((continuous_const.mul hv).intervalIntegrable ..)
    _ = M * |Real.arctan t| := by
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun u _ => Real.hasDerivAt_arctan u) (hv.intervalIntegrable ..),
        Real.arctan_zero,sub_zero,abs_mul,abs_of_nonneg hM]
    _ ≤ _ := mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith [Real.neg_pi_div_two_lt_arctan t],
      (Real.arctan_lt_pi_div_two t).le⟩) hM

theorem slow_position_of_means (g : Geometry) (hg : Admissible g.seed g.speed g.c g.E)
    (L : ℕ) {C : ℝ} (hC : 0 < C)
    (hmean : ∀ cell i, i ∈ Finset.Icc 1 L → ∀ t, belongs cell t →
      ‖(coefficients (inCell g cell) L).m i t‖ ≤ C * Real.cosh t^(3*i-1)) :
    ∃ B > (0:ℝ), ∀ N ≥ 1, ∀ t : ℝ,
      ‖slowCurve g.seed g.speed g.c g.E L N t - gamma g.seed g.c t‖ ≤ B / N := by
  obtain ⟨B,hB,hjet⟩ := slow_jet_of_means g hg L 0 hC hmean
  refine ⟨B*(Real.pi/2),mul_pos hB (by positivity),fun N hN t => ?_⟩
  let γ := slowCurve g.seed g.speed g.c g.E L N
  let d := fun u => γ u - gamma g.seed g.c u
  let v := fun u => deriv γ u - seedY g.seed g.c u
  have hγ := slowCurve_smooth g hg L N
  have hd (u : ℝ) : HasDerivAt d (v u) u :=
    ((hγ.differentiable (by simp) u).hasDerivAt).sub (by
      have hy := (seedY_smooth g.seed hg.2.1 hg.2.2.1).continuous
      exact intervalIntegral.integral_hasDerivAt_right (hy.intervalIntegrable 0 u)
        (hy.stronglyMeasurableAtFilter _ _) hy.continuousAt)
  have hv : Continuous v := ((contDiff_infty_iff_deriv.mp hγ).2.sub (seedY_smooth _ hg.2.1 hg.2.2.1)).continuous
  have h := slow_displacement_bound hd hv (div_nonneg hB.le (Nat.cast_nonneg N)) (hjet N hN) t
  have h0 : d 0 = 0 := by simp [d,γ,slowCurve,gamma]
  rw [h0,sub_zero] at h
  convert h using 1
  ring

/-- For the actual family, (3.7), (3.8), and the positive-jet bound already imply
both estimates on the slow curve in (3.9). -/
theorem constructed_bounds_of_estimates (g : Geometry) (hg : Admissible g.seed g.speed g.c g.E) (L : ℕ)
    (hp : ∀ j h : ℕ, ∃ C > (0:ℝ), ∀ cell i, i ∈ Finset.Icc 1 L → ∀ p : Plane,
      belongs cell p.1 → ‖mixedD j h ((coefficients (inCell g cell) L).U i) p‖ ≤ C*Real.cosh p.1^(3*i-2))
    (hm : ∀ j : ℕ, ∃ C > (0:ℝ), ∀ cell i, i ∈ Finset.Icc 1 L → ∀ t, belongs cell t →
      ‖iteratedDeriv j ((coefficients (inCell g cell) L).m i) t‖ ≤ C*Real.cosh t^(3*i-1))
    (hd : ∀ j h : ℕ, ∃ C > (0:ℝ), ∀ N ≥ 1, ∀ p k,
      |mixedD j h (fun u => metricEntries ((constructed g.seed g.speed g.c g.E).F L N) u k -
        target g.seed g.c u k) p| ≤ C*(N:ℝ)^((h:ℤ)-L)*Real.cosh p.1^(8*(h:ℤ)+2-5*L))
    (hj : ∀ r : ℕ, 0 < r → ∃ C > (0:ℝ), ∀ N ≥ 1, ∀ j h : ℕ, j+h = r → ∀ p : Plane,
      ‖mixedD j h ((constructed g.seed g.speed g.c g.E).F L N) p‖ ≤ C*(weight N p.1)^r) :
    Bounds g.seed g.c (constructed g.seed g.speed g.c g.E) L := by
  refine ⟨?_,?_,hd,hj,?_,?_⟩
  · intro j h
    obtain ⟨C,hC,hp⟩ := hp j h
    exact ⟨C,hC,fun _ _ => hp⟩
  · intro j
    obtain ⟨C,hC,hm⟩ := hm j
    exact ⟨C,hC,fun _ _ => hm⟩
  · obtain ⟨C,hC,hm⟩ := hm 0
    exact slow_position_of_means g hg L hC hm
  · intro j
    obtain ⟨C,hC,hm⟩ := hm j
    exact slow_jet_of_means g hg L j hC hm

end HyperbolicPlane.Profiles.Planar
