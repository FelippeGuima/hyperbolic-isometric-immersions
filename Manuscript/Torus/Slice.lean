import Manuscript.Torus.Single

/-! # Decay of the Fourier coefficients of one-variable slices

At nonzero frequency, integrate by parts k times. Periodicity cancels
the boundary term at every order. The zero frequency needs only the
bound on the function itself. -/

noncomputable section
open Real MeasureTheory Set
open scoped ContDiff
namespace Manuscript.Torus

variable {T : ℝ} {i : ℤ} {g : ℝ → ℝ}

private theorem single_by_parts (hT : 0 < T) (hi : i ≠ 0) (hg : Differentiable ℝ g)
    (hg' : Continuous (deriv g)) (hp : Function.Periodic g T) :
    single T (fun x => (g x : ℂ)) i = (T : ℂ) / (2 * π * Complex.I * i) *
      single T (fun x => (↑(deriv g x) : ℂ)) i := by
  have he : g T = g 0 := by simpa using hp 0
  rw [single_eq_on hT, single_eq_on hT]
  rw [fourierCoeffOn_of_hasDerivAt hT hi
    (fun x _ => (hg x).hasDerivAt.ofReal_comp)
    ((Complex.continuous_ofReal.comp hg').intervalIntegrable _ _)]
  rw [he, sub_self, mul_zero, zero_sub, Complex.ofReal_zero, sub_zero]
  simp only [neg_mul, div_neg_eq_neg_div]
  ring

theorem single_iterate (hT : 0 < T) (hi : i ≠ 0) (hg : ContDiff ℝ ∞ g)
    (hp : Function.Periodic g T) (k : ℕ) :
    single T (fun x => (g x : ℂ)) i = ((T : ℂ) / (2 * π * Complex.I * i))^k *
      single T (fun x => (↑(iteratedDeriv k g x) : ℂ)) i := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hp' : Function.Periodic (iteratedDeriv k g) T := by
      have h := iteratedDeriv_comp_add_const k g T
      rw [show (fun t => g (t + T)) = g from funext hp] at h
      exact fun t => congrFun h.symm t
    have hd := hg.differentiable_iteratedDeriv k (WithTop.coe_lt_coe.mpr (ENat.coe_lt_top k))
    have hc := hg.continuous_iteratedDeriv (k+1) (WithTop.coe_le_coe.mpr le_top)
    rw [iteratedDeriv_succ] at hc
    rw [ih, single_by_parts hT hi hd hc hp', iteratedDeriv_succ, pow_succ]
    simp only [mul_assoc]

private theorem factor_le (hT : 0 < T) (hi : i ≠ 0) :
    ‖(T : ℂ) / (2 * π * Complex.I * i)‖ ≤ max 1 (T/π) / (1 + |(i:ℝ)|) := by
  have h : 1 ≤ |(i:ℝ)| := by exact_mod_cast Int.one_le_abs hi
  have hi' := zero_lt_one.trans_le h
  rw [norm_div, norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    Complex.norm_I, Complex.norm_intCast, show ‖(2:ℂ)‖ = 2 by norm_num,
    abs_of_pos hT, abs_of_pos pi_pos, mul_one]
  refine le_trans ?_ (div_le_div_of_nonneg_right (le_max_right ..) (by positivity))
  rw [div_div]
  exact div_le_div_of_nonneg_left hT.le (by positivity)
    (by nlinarith only [mul_le_mul_of_nonneg_left h pi_pos.le])

theorem single_decay (hT : 0 < T) (hg : ContDiff ℝ ∞ g)
    (hp : Function.Periodic g T) (k : ℕ) {M : ℝ} (hM : 0 ≤ M)
    (hm : ∀ l ≤ k, ∀ t, ‖iteratedDeriv l g t‖ ≤ M) (i : ℤ) :
    ‖single T (fun x => (g x : ℂ)) i‖ ≤ (max 1 (T/π))^k * M / (1 + |(i:ℝ)|)^k := by
  by_cases hi : i = 0
  · subst i
    simp only [Int.cast_zero, abs_zero, add_zero, one_pow, div_one]
    refine (single_bound hT (M := M) ?_ _).trans
      (le_mul_of_one_le_left hM (one_le_pow₀ (le_max_left ..)))
    intro t
    simpa using hm 0 (Nat.zero_le _) t
  rw [single_iterate hT hi hg hp k, norm_mul, norm_pow, mul_div_right_comm, ← div_pow]
  refine mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (factor_le hT hi) k)
    (single_bound hT ?_ _) (norm_nonneg _) (by positivity)
  intro t
  simpa using hm k le_rfl t

end Manuscript.Torus
