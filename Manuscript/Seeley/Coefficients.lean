import Mathlib

/-! # Coefficients for Seeley's normal extension in §8

Interpolate monomials at 1 using the nodes -2^k. Each fixed coefficient
converges as the number of nodes increases. Shifting all nodes by one index
gives a summable majorant for every moment, so the same coefficients work
simultaneously for all derivative orders. -/

noncomputable section
open Filter Finset Polynomial
open scoped Topology

namespace Manuscript.Seeley

private def node (k : ℕ) : ℝ := -(2:ℝ)^k

private theorem node_injective : Function.Injective node := by
  intro i j h
  exact (pow_right_strictMono₀ (by norm_num : (1:ℝ) < 2)).injective (neg_injective h)

private def factor (k j : ℕ) : ℝ :=
  if j = k then 1 else (1 + 2^j) / (2^j - 2^k)

private def weight (n k : ℕ) : ℝ :=
  if k < n then ∏ j ∈ range n, factor k j else 0

private theorem weight_eq_basis {n k : ℕ} (hk : k < n) :
    weight n k = eval 1 (Lagrange.basis (range n) node k) := by
  rw [weight, if_pos hk, ← prod_erase_mul (range n) (factor k) (mem_range.mpr hk)]
  rw [show factor k k = 1 by simp [factor], mul_one, Lagrange.basis, eval_prod]
  refine prod_congr rfl fun j hj => ?_
  rw [factor, if_neg (mem_erase.mp hj).1, Lagrange.basisDivisor]
  simp only [eval_mul, eval_C, eval_sub, eval_X, node]
  rw [neg_sub_neg, sub_neg_eq_add, div_eq_inv_mul]

private theorem finite_moment {m n : ℕ} (h : m < n) :
    ∑' k, weight n k * (node k)^m = 1 := by
  rw [tsum_eq_sum (s := range n) (fun k hk => by simp [weight, show ¬ k < n by simpa using hk])]
  have he := Lagrange.eq_interpolate (s := range n) (f := (X:ℝ[X])^m)
    node_injective.injOn (by rw [degree_X_pow,card_range]; exact_mod_cast h)
  have he' := congrArg (eval 1) he.symm
  simp only [Lagrange.interpolate_apply, eval_finset_sum, eval_mul, eval_C, eval_pow,
    eval_X, one_pow] at he'
  refine Eq.trans (sum_congr rfl ?_) he'
  exact fun k hk => by rw [weight_eq_basis (mem_range.mp hk), mul_comm]

/-- The fixed coefficients used at both endpoints, independent of derivative order. -/
def a (k : ℕ) : ℝ := ∏' j, factor k j

private theorem factor_multipliable (k : ℕ) : Multipliable (factor k) := by
  have hsum : Summable (fun j => factor k j - 1) := by
    apply Summable.of_norm_bounded_eventually
      ((summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1/2)
        (by norm_num)).mul_left (2*(1+2^k)))
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [eventually_gt_atTop k] with j hj
    have h : 2^k * 2 ≤ (2:ℝ)^j := by
      rw [← pow_succ]
      exact pow_le_pow_right₀ (by norm_num) hj
    have hp : 0 < (2:ℝ)^j - 2^k := by linarith [show (0:ℝ) < 2^k by positivity]
    rw [factor, if_neg hj.ne', div_sub_one hp.ne', Real.norm_eq_abs]
    rw [show (1:ℝ) + 2^j - (2^j - 2^k) = 1 + 2^k by ring, abs_of_pos (by positivity)]
    rw [one_div, inv_pow, ← div_eq_mul_inv, div_le_div_iff₀ hp (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (1:ℝ)+2^k)]
  simpa only [add_sub_cancel] using Real.multipliable_one_add_of_summable hsum

private theorem tendsto_weight (k : ℕ) : Tendsto (fun n => weight n k) atTop (𝓝 (a k)) := by
  refine (factor_multipliable k).hasProd.tendsto_prod_nat.congr' ?_
  filter_upwards [eventually_gt_atTop k] with n hn
  exact (if_pos hn).symm

private theorem factor_shift (k j : ℕ) : |factor (k+1) (j+1)| ≤ |factor k j| := by
  by_cases h : j = k
  · simp [factor,h]
  rw [factor, if_neg (by omega), factor, if_neg h, pow_succ, pow_succ, ← sub_mul,
    show (1:ℝ) + 2^j * 2 = (1/2 + 2^j) * 2 by ring,
    mul_div_mul_right _ _ (by norm_num : (2:ℝ) ≠ 0), abs_div, abs_div,
    abs_of_pos (show (0:ℝ) < 1/2 + 2^j by positivity),
    abs_of_pos (show (0:ℝ) < 1 + 2^j by positivity)]
  exact div_le_div_of_nonneg_right (by linarith) (abs_nonneg _)

private theorem factor_initial (k : ℕ) : |factor (k+1) 0| ≤ 2 / 2^k := by
  have h : (1:ℝ) ≤ 2^k := one_le_pow₀ (by norm_num)
  rw [factor, if_neg (by omega), pow_zero, pow_succ, abs_div, abs_of_pos (by norm_num),
    abs_of_neg (by linarith), one_add_one_eq_two]
  exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)

/-- A majorant over all truncations. Its successive ratios are at most 2/2^k. -/
private def bound (k : ℕ) : ℝ := ⨆ n, |weight n k|

private theorem weight_le (n k : ℕ) : |weight n k| ≤ bound k :=
  le_ciSup (tendsto_weight k).abs.bddAbove_range n

private theorem bound_nonneg (k : ℕ) : 0 ≤ bound k :=
  (abs_nonneg _).trans (weight_le 0 k)

private theorem bound_succ (k : ℕ) : bound (k+1) ≤ bound k * (2 / 2^k) := by
  apply ciSup_le
  intro n
  by_cases hn : k+1 < n
  · obtain _ | n := n
    · omega
    have h : (∏ j ∈ range n, |factor k j|) = |weight n k| := by
      rw [weight, if_pos (by omega), Finset.abs_prod]
    rw [weight, if_pos hn, prod_range_succ', abs_mul, Finset.abs_prod]
    refine mul_le_mul ?_ (factor_initial k) (abs_nonneg _) (bound_nonneg k)
    exact (prod_le_prod (fun _ _ => abs_nonneg _) (fun j _ => factor_shift k j)).trans
      (h.le.trans (weight_le n k))
  · rw [weight, if_neg hn, abs_zero]
    exact mul_nonneg (bound_nonneg k) (by positivity)

private theorem summable_bound (m : ℕ) : Summable (fun k => bound k * ((2:ℝ)^k)^m) := by
  apply summable_of_ratio_norm_eventually_le (by norm_num : (1:ℝ)/2 < 1)
  filter_upwards [eventually_ge_atTop (m+2)] with k hk
  have h := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hk
  rw [pow_add] at h
  have h' : (2:ℝ) / 2^k * 2^m ≤ 1/2 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    linarith
  rw [Real.norm_of_nonneg (mul_nonneg (bound_nonneg _) (by positivity)),
    Real.norm_of_nonneg (mul_nonneg (bound_nonneg _) (by positivity)), pow_succ, mul_pow]
  calc
    _ ≤ bound k * (2 / 2^k) * ((2^k)^m * 2^m) :=
      mul_le_mul_of_nonneg_right (bound_succ k) (by positivity)
    _ = (2 / 2^k * 2^m) * (bound k * (2^k)^m) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h' (mul_nonneg (bound_nonneg _) (by positivity))

/-- Absolute convergence at every order controls the differentiated series. -/
theorem summable_abs (m : ℕ) : Summable (fun k => |a k| * ((2:ℝ)^k)^m) := by
  refine Summable.of_nonneg_of_le (fun _ => by positivity) ?_ (summable_bound m)
  intro k
  exact mul_le_mul_of_nonneg_right
    (le_of_tendsto' (tendsto_weight k).abs (fun n => weight_le n k)) (by positivity)

private theorem moment_norm (x : ℝ) (k m : ℕ) :
    ‖x * (node k)^m‖ = |x| * ((2:ℝ)^k)^m := by
  rw [Real.norm_eq_abs, abs_mul, abs_pow, node, abs_neg, abs_of_pos (show (0:ℝ) < 2^k by positivity)]

/-- The m-th moment is exactly 1, so all normal derivatives match at the seam. -/
theorem moment (m : ℕ) : HasSum (fun k => a k * (-(2:ℝ)^k)^m) 1 := by
  have hs : Summable (fun k => a k * (node k)^m) :=
    Summable.of_norm_bounded (summable_abs m) fun k => (moment_norm _ k m).le
  have ht := tendsto_tsum_of_dominated_convergence (f := fun n k => weight n k * (node k)^m)
    (g := fun k => a k * (node k)^m) (summable_bound m)
    (fun k => (tendsto_weight k).mul_const _) (Eventually.of_forall fun n k => by
      rw [moment_norm]
      exact mul_le_mul_of_nonneg_right (weight_le n k) (by positivity))
  refine hs.hasSum_iff.mpr (tendsto_nhds_unique_of_eventuallyEq ht tendsto_const_nhds ?_)
  filter_upwards [eventually_gt_atTop m] with n hn
  exact finite_moment hn

/-- Matching an arbitrary vector-valued derivative at the seam. -/
theorem moment_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (m : ℕ) (v : E) : HasSum (fun k => a k • ((-(2:ℝ)^k)^m • v)) v := by
  simpa only [mul_smul, one_smul] using (moment m).smul_const v

theorem coefficients : ∃ b : ℕ → ℝ, ∀ m : ℕ, HasSum (fun k => b k * (-(2:ℝ)^k)^m) 1 :=
  ⟨a,moment⟩

end Manuscript.Seeley
