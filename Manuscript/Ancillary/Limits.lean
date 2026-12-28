import HyperbolicSpace.Definitions
import Manuscript.Statements
import Manuscript.Seed
import Manuscript.EstimateStrip

/- The shared definitions for this module are in HyperbolicSpace.Definitions. -/

/-! The two simultaneous uniform limits at the beginning of §6.
Both estimates are on the entire physical plane in the sheared
coordinates of §3, with no restriction on its radial or horizontal span. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open Set Filter Topology
open scoped ContDiff Real RealInnerProductSpace
open IndependentApproximation

namespace Manuscript.ApproximationLimits

variable {c Ω : ℝ} {χ lam : ℝ → ℝ} {P : ℕ → Expansion} {N L : ℕ}

theorem norm_estimate {w : Space} {B : ℝ} (h : boundedBy w B) : ‖w‖ ≤ 2 * B := by
  have hB : 0 ≤ B := (abs_nonneg _).trans (h 0)
  rw [EuclideanSpace.norm_eq,Real.sqrt_le_left (by positivity : 0 ≤ 2 * B)]
  calc
    _ ≤ ∑ _ : Fin 4, B^2 := Finset.sum_le_sum fun i _ =>
      pow_le_pow_left₀ (norm_nonneg _) (by rw [Real.norm_eq_abs]; exact h i) _
    _ = _ := by simp; ring

theorem positive_k (hN : 1 ≤ N) (b : Strip) : 0 < k N b := by
  have hd : 0 < d b := by cases b <;> simp [d]
  unfold k
  positivity

private theorem profile_weight {b : Strip} {i : ℕ} {t C : ℝ}
    (hN : 1 ≤ N) (hi : 1 ≤ i) (hC : 0 < C) (ht : onStrip b t) :
    z N b ^ i * (2 * (C * a t ^ (3 * i - 2))) ≤ 2 * C * 4 ^ i / N := by
  have hn : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hz : 0 < z N b := inv_pos.mpr (positive_k hN b)
  have ha : a t ^ (3 * i - 2) ≤ (4 * d b) ^ i := by
    calc
      _ ≤ a t ^ (8 * i) := pow_le_pow_right₀ (a_ge_one t) (by omega)
      _ ≤ _ := by rw [pow_mul]; exact pow_le_pow_left₀ (by positivity) (strip_frequency ht) _
  have hcancel : z N b * (4 * d b) = 4 / N := by
    have hd : 0 < d b := by cases b <;> simp [d]
    have hn' := zero_lt_one.trans_le hn
    unfold z k
    field_simp
  calc
    _ = 2 * C * (z N b ^ i * a t ^ (3 * i - 2)) := by ring
    _ ≤ 2 * C * (z N b ^ i * (4 * d b) ^ i) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ha (by positivity)) (by positivity)
    _ = 2 * C * 4 ^ i / (N : ℝ) ^ i := by
      rw [← mul_pow,hcancel,div_pow,mul_div_assoc]
    _ ≤ _ := by
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      simpa using pow_le_pow_right₀ hn hi

theorem position_bound (ha : ∀ N ≥ 1, ansatz c Ω χ lam L N (P N))
    (hp : profileBounds L P) (hs : slowBounds c P) :
    ∃ A : ℝ, ∀ N ≥ 1, ∀ u, dist (seedMap c u) ((P N).F u) ≤ A / N := by
  obtain ⟨C,hC,hU⟩ := hp 0
  obtain ⟨S,_,hS⟩ := hs.1
  refine ⟨2*S + ∑ i ∈ Finset.Icc 1 L, 2*C*4^i,?_⟩
  rintro N hN ⟨t,x⟩
  obtain ⟨b,hb,_⟩ := strip_uniqueDiff (t,x)
  change onStrip b t at hb
  have hw := (ha N hN).2.2.2 b t hb
  rw [dist_comm,dist_eq_norm,hw.1,seedMap]
  dsimp only
  rw [add_sub_right_comm,add_sub_add_right_eq_sub,add_div,Finset.sum_div]
  refine (norm_add_le ..).trans (add_le_add ?_ ((norm_sum_le ..).trans ?_))
  · simpa only [div_eq_mul_inv,mul_assoc] using norm_estimate (hS N hN t)
  · apply Finset.sum_le_sum
    intro i hi
    have hu : boundedBy ((P N).U b i (t,k N b*x)) (C * a t ^ (3*i-2)) := by
      simpa [mixed] using (hU N hN b t hb i hi).1 0 0 le_rfl (k N b*x)
    have hz : 0 < z N b := inv_pos.mpr (positive_k hN b)
    rw [norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ z N b ^ i)]
    exact (mul_le_mul_of_nonneg_left (norm_estimate hu) (by positivity)).trans
      (profile_weight hN (Finset.mem_Icc.mp hi).1 hC hb)

theorem defect_weight (hL : 2 ≤ L) (hN : 1 ≤ N) (t : ℝ) :
    defectWeight L N 0 t ≤ (N:ℝ)⁻¹ := by
  have hn : (1:ℝ) ≤ N := by exact_mod_cast hN
  unfold defectWeight
  have ht : a t ^ (8 * ((0:ℕ):ℤ) + 2 - 5 * L) ≤ 1 :=
    zpow_le_one_of_nonpos₀ (a_ge_one t) (by omega)
  apply le_trans (mul_le_of_le_one_right (by positivity) ht)
  rw [Nat.cast_zero,zero_sub,zpow_neg,zpow_natCast]
  exact inv_anti₀ (by positivity) (by simpa using pow_le_pow_right₀ hn (show 1 ≤ L by omega))

theorem metric_bound (hL : 2 ≤ L) (hd : defectBounds c L P) :
    ∃ C : ℝ, ∀ N ≥ 1, ∀ u i j, |error c (P N).F i j u| ≤ C / N := by
  obtain ⟨C,hC,h⟩ := hd 0 0
  refine ⟨C,fun N hN u i j => ?_⟩
  have he := h N hN i j u
  simp only [mixed,iteratedDeriv_zero] at he
  rw [div_eq_mul_inv]
  exact he.trans (mul_le_mul_of_nonneg_left (defect_weight hL hN u.1) hC.le)

theorem uniform_limits (hL : 2 ≤ L)
    (ha : ∀ N ≥ 1, ansatz c Ω χ lam L N (P N))
    (hp : profileBounds L P) (hs : slowBounds c P) (hd : defectBounds c L P) :
    TendstoUniformly (fun N => (P N).F) (seedMap c) atTop ∧
    TendstoUniformly (fun N => gram (P N).F) (desired c) atTop := by
  obtain ⟨A,hA⟩ := position_bound ha hp hs
  obtain ⟨C,hC⟩ := metric_bound hL hd
  constructor
  · refine Metric.tendstoUniformly_iff.mpr (fun ε hε => ?_)
    filter_upwards [eventually_ge_atTop 1,
      (tendsto_const_div_atTop_nhds_zero_nat A).eventually (gt_mem_nhds hε)] with N hN h
    exact fun u => (hA N hN u).trans_lt h
  · refine Metric.tendstoUniformly_iff.mpr (fun ε hε => ?_)
    filter_upwards [eventually_ge_atTop 1,
      (tendsto_const_div_atTop_nhds_zero_nat C).eventually (gt_mem_nhds hε)] with N hN h
    intro u
    rw [dist_comm,dist_pi_lt_iff hε]
    intro i
    rw [dist_pi_lt_iff hε]
    intro j
    rw [Real.dist_eq]
    exact (hC N hN u i j).trans_lt h

end Manuscript.ApproximationLimits
