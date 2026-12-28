import HyperbolicSpace.Definitions
import Manuscript.Planar.CorrectionData
import Manuscript.Planar.Strip
import Manuscript.Correction
import HyperbolicPlane.TubeTail

/- The shared definitions for this module are in HyperbolicSpace.Definitions. -/

/-! Section 7. Transverse decay and the corrected graphs at a single truncation
order for all sufficiently large frequency parameters. -/

noncomputable section
open Filter
open scoped ContDiff
namespace HyperbolicPlane.Profiles.Planar
open IndependentApproximation (β)

variable {s : Seed} {Ω c : ℝ} {A : Approximation}

theorem gamma_transverse (s : Seed) {c : ℝ} (hc : 0 < c) (hc1 : c < 1)
    (t : ℝ) (i : Fin 4) (hi : i = 2 ∨ i = 3) : gamma s c t i = 0 := by
  let pr := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) i
  have hz (u : ℝ) : seedY s c u i = 0 := by
    rcases hi with rfl | rfl
    · exact (IndependentApproximation.Y_planar c u).1
    · exact (IndependentApproximation.Y_planar c u).2
  change pr (∫ u in (0 : ℝ)..t, seedY s c u) = 0
  rw [← pr.intervalIntegral_comp_comm ((seedY_smooth s hc hc1).continuous.intervalIntegrable ..)]
  change (∫ u in (0 : ℝ)..t, seedY s c u i) = 0
  simp [hz]

private theorem wave_factor {N i : ℕ} (hN : 1 ≤ N) (hi : 1 ≤ i)
    (cell : Cell) {t : ℝ} (ht : belongs cell t) :
    let k : ℝ := N * multiplier cell
    k⁻¹ ^ i * Real.cosh t ^ (3 * i - 2) ≤ (4 : ℝ)^i / N := by
  have h := oscillation_frequency_decay (m := 1) (h := 0) hN hi hi cell ht
  have ha : Real.cosh t ^ (-7 : ℤ) ≤ 1 :=
    zpow_le_one_of_nonpos₀ (Real.one_le_cosh _) (by norm_num)
  simp only [pow_zero, mul_one, Nat.cast_zero, Nat.cast_one, zero_sub, mul_zero, zpow_neg_one,
    show -(2 : ℤ) - 5 = -7 by norm_num] at h
  refine h.trans ?_
  rw [div_eq_mul_inv]
  exact mul_le_of_le_one_right (by positivity) ha

/-- The order-zero profile bound and the frequency decay suffice for the
entire oscillatory sum, starting at index 1. -/
private theorem oscillation_sum_bound {L : ℕ} (hb : Bounds s c A L) :
    ∃ K ≥ (0 : ℝ), ∀ N : ℕ, 1 ≤ N → ∀ cell (p : Plane), belongs cell p.1 →
      let k : ℝ := N * multiplier cell
      ‖∑ i ∈ Finset.Icc 1 L, (k⁻¹)^i • A.U L N cell i (p.1, k * p.2)‖ ≤ K / N := by
  obtain ⟨C, hC, hu⟩ := hb.profiles 0 0
  refine ⟨∑ i ∈ Finset.Icc 1 L, C * (4 : ℝ)^i, Finset.sum_nonneg fun i _ => by positivity, ?_⟩
  intro N hN cell p ht
  let k : ℝ := N * multiplier cell
  have hk : 0 < k := mul_pos (by exact_mod_cast (zero_lt_one.trans_le hN))
    (by exact_mod_cast multiplier_pos cell)
  dsimp only
  rw [Finset.sum_div]
  apply (norm_sum_le ..).trans
  apply Finset.sum_le_sum
  intro i hi
  have h₁ : ‖A.U L N cell i (p.1, k * p.2)‖ ≤ C * Real.cosh p.1 ^ (3 * i - 2) :=
    hu N hN cell i hi (p.1, k * p.2) ht
  have h₂ := wave_factor hN (Finset.mem_Icc.mp hi).1 cell ht
  change ‖(k⁻¹)^i • A.U L N cell i (p.1, k * p.2)‖ ≤ _
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
  calc
    _ ≤ k⁻¹ ^ i * (C * Real.cosh p.1 ^ (3 * i - 2)) :=
      mul_le_mul_of_nonneg_left h₁ (by positivity)
    _ = C * (k⁻¹ ^ i * Real.cosh p.1 ^ (3 * i - 2)) := by ring
    _ ≤ C * ((4 : ℝ)^i / N) := mul_le_mul_of_nonneg_left h₂ hC.le
    _ = _ := by ring

/-- The last two coordinates are uniformly O(1/N) for each fixed L.
Only the slow-position bound is needed for the slow curve. -/
theorem transverse_bound (hc : 0 < c) (hc1 : c < 1)
    (ha : Approximates s Ω c normalFrame A) (L : ℕ) (hL : 2 ≤ L) :
    ∃ K > (0 : ℝ), ∀ N ≥ 1, ∀ p : Plane, ∀ i : Fin 4, (i = 2 ∨ i = 3) →
      |A.F L N p i| ≤ K / N := by
  obtain ⟨hexp,hb⟩ := ha L hL
  obtain ⟨B,hB,hslow⟩ := hb.slowPosition
  obtain ⟨D,hD,hsum⟩ := oscillation_sum_bound hb
  refine ⟨B + D, by positivity, ?_⟩
  intro N hN p i hi
  let cell := cellAt p.1
  have ht : belongs cell p.1 := cellAt_spec _
  let k : ℝ := N * multiplier cell
  let w := ∑ j ∈ Finset.Icc 1 L, (k⁻¹)^j • A.U L N cell j (p.1, k * p.2)
  have he : e₁ i = 0 := by rcases hi with rfl | rfl <;> rfl
  have hv : |A.slow L N p.1 i - gamma s c p.1 i| ≤ B / N :=
    (norm_le_pi_norm (A.slow L N p.1 - gamma s c p.1) i).trans (hslow N hN p.1)
  rw [gamma_transverse s hc hc1 p.1 i hi, sub_zero] at hv
  have hw : |w i| ≤ D / N := (norm_le_pi_norm w i).trans (hsum N hN cell p ht)
  rw [(hexp N hN).position cell p ht, add_div]
  change |A.slow L N p.1 i + c * p.2 * e₁ i + w i| ≤ _
  rw [he, mul_zero, add_zero]
  exact (abs_add_le _ _).trans (add_le_add hv hw)

private theorem correction_weight {C : ℝ} (hC : 0 < C) {N : ℕ} (hN : 1 ≤ N) (t : ℝ) :
    C * weight N t ^ (-(2 : ℝ)) ≤ C / (N : ℝ) ^ 2 := by
  have hnp : 0 < (N : ℝ) := by positivity
  have hwt : (N : ℝ) ≤ weight N t := le_mul_of_one_le_right hnp.le
    (one_le_pow₀ (by linarith [Real.one_le_cosh t]))
  rw [Real.rpow_neg (hnp.le.trans hwt), Real.rpow_two, ← div_eq_mul_inv]
  exact div_le_div_of_nonneg_left hC.le (by positivity) (pow_le_pow_left₀ hnp.le hwt _)

theorem CorrectedGraph.uniform_estimate {L N : ℕ} {C : ℝ} {F : Surface}
    (h : CorrectedGraph s c A L N C F) (hC : 0 < C) (p : Plane) :
    ‖F p - A.F L N p‖ + ‖fderiv ℝ (F - A.F L N) p‖ ≤ C / (N : ℝ)^2 :=
  (h.estimate p).trans (correction_weight hC (le_trans (by decide) h.frequency) _)

/-- The correction theorem chooses L once. Proposition 4.1 then applies to
the corrections at this L as soon as the derivative bound is below ε. -/
theorem fixed_index_realizations (hc : 0 < c) (hc1 : c < 1)
    (ha : Approximates s Ω c normalFrame A) (hg : IndependentGraph.Proposition4_1 A.F)
    (hi : HasUniformInverse A.F) :
    ∃ L ≥ 4, ∃ C > (0 : ℝ), ∀ᶠ N in atTop, ∃ F, CorrectedGraph s c A L N C F := by
  obtain ⟨hs,hd,hr⟩ := analytic_inputs hc hc1 ha hi
  obtain ⟨L,hL,C,hC,m,hm,hcorr⟩ :=
    Manuscript.analyticTail (target s c) A.F 4 hs hd hr 2 (by norm_num)
  obtain ⟨ε,hε,ht⟩ := hg
  obtain ⟨n,_,hstable⟩ := ht L (by omega)
  obtain ⟨K,hK,hthin⟩ := transverse_bound hc hc1 ha L (by omega)
  obtain ⟨k,hk⟩ := exists_nat_gt (C / ε)
  refine ⟨L,hL,C + K,add_pos hC hK,?_⟩
  filter_upwards [eventually_ge_atTop m, eventually_ge_atTop n, eventually_ge_atTop k]
    with N hNm hNn hNk
  have hN : 1 ≤ N := by omega
  have hnr : 1 ≤ (N : ℝ) := by exact_mod_cast hN
  have hnp := zero_lt_one.trans_le hnr
  obtain ⟨F,hF,hmet,hbound⟩ := hcorr N hNm
  have hsmall (p : Plane) :
      ‖F p - A.F L N p‖ + ‖fderiv ℝ (F - A.F L N) p‖ ≤ C / N :=
    ((hbound p).trans (correction_weight hC hN _)).trans
      (div_le_div_of_nonneg_left hC.le hnp (le_self_pow₀ hnr (by decide : 2 ≠ 0)))
  have htol : C / (N : ℝ) ≤ ε := by
    rw [div_le_iff₀ hnp, mul_comm]
    exact (div_le_iff₀ hε).mp (hk.le.trans (by exact_mod_cast hNk))
  have hH : IndependentGraph.Allowed ε (F - A.F L N) := by
    have hsm := ((ha L (by omega)).1 N hN).smooth
    exact ⟨(contDiff_iff_contDiffAt.mpr fun p => (hF p).contDiffAt).sub (hsm.of_le (by simp)),
      fun p => (le_add_of_nonneg_left (norm_nonneg _)).trans ((hsmall p).trans htol)⟩
  have hfg := hstable N hNn _ hH
  rw [add_sub_cancel] at hfg
  refine ⟨F, hm.trans hNm, hF, hmet, ?_, hfg.1, hfg.2,
    unshear_realization s hc hc1 F hF hfg.1.2.2.1 hfg.1.2.2.2 hmet, ?_⟩
  · intro p
    apply (hbound p).trans
    have hw : 0 ≤ weight N p.1 := by unfold weight; positivity
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hK.le) (Real.rpow_nonneg hw _)
  · intro p i hi
    have hu : |F p i - A.F L N p i| ≤ C / N :=
      (PiLp.norm_apply_le (F p - A.F L N p) i).trans
        ((le_add_of_nonneg_right (norm_nonneg _)).trans (hsmall p))
    rw [add_div]
    calc
      _ = |(F p i - A.F L N p i) + A.F L N p i| := by rw [sub_add_cancel]
      _ ≤ _ := (abs_add_le _ _).trans (add_le_add hu (hthin N hN p i hi))

theorem main_of_planar_estimates (hc : 0 < c) (hc1 : c < 1)
    (ha : Approximates s Ω c normalFrame A) (hg : IndependentGraph.Proposition4_1 A.F)
    (hi : HasUniformInverse A.F) : MainStatement := by
  obtain ⟨_,_,_,_,h⟩ := fixed_index_realizations hc hc1 ha hg hi
  obtain ⟨_,F,hF⟩ := h.exists
  exact ⟨F ∘ unshear (β c), hF.realization⟩

end HyperbolicPlane.Profiles.Planar
