import HyperbolicSpace.Algebra

/-!
# Smallness in a larger derivative scale

On each coordinate line, a bound on the second derivative and a small
uniform bound on values force the first derivative to be small. Repeating
this argument controls a fixed ordered derivative. Increasing the exponent
from A to A + 1 absorbs the remaining orders uniformly.
-/

noncomputable section
open scoped ContDiff
open Filter
namespace HyperbolicSpace.Annulus

private theorem derivative_on_line {g : Scalar} (hg : ContDiff ℝ ∞ g)
    (i : Bool) (p : Plane) (x : ℝ) :
    HasDerivAt (fun r : ℝ => g (p + r • dir i)) (diff i g (p + x • dir i)) x := by
  have d : HasDerivAt (fun r : ℝ => p + r • dir i) (dir i) x := by
    simpa using ((hasDerivAt_id' x).smul_const (dir i)).const_add p
  exact (hg.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt x d

/-- Compare a difference quotient to the derivative at the base point,
using a second application of the mean value theorem on the same line. -/
private theorem diff_small_at {g : Scalar} {M r ε : ℝ} (i : Bool)
    (hg : ContDiff ℝ ∞ g) (hM : 0 ≤ M) (hr : 0 < r) (hm : M * r ≤ ε / 2)
    (h0 : ∀ p, |g p| ≤ ε * r / 4) (h2 : ∀ p, |diff i (diff i g) p| ≤ M)
    (p : Plane) : |diff i g p| ≤ ε := by
  let G := fun x : ℝ => g (p + x • dir i)
  let D := fun x : ℝ => diff i g (p + x • dir i)
  let H := fun x : ℝ => diff i (diff i g) (p + x • dir i)
  have hd (x : ℝ) : HasDerivAt G (D x) x := derivative_on_line hg i p x
  have hh (x : ℝ) : HasDerivAt D (H x) x :=
    derivative_on_line (diff_smooth hg i) i p x
  obtain ⟨c,hc,he⟩ := exists_hasDerivAt_eq_slope G D hr
    (fun x _ => (hd x).continuousAt.continuousWithinAt) (fun x _ => hd x)
  have hc' : |D c| ≤ ε / 2 := by
    rw [he, sub_zero, abs_div, abs_of_pos hr, div_le_iff₀ hr]
    apply (abs_sub (G r) (G 0)).trans
    have hG (x) : |G x| ≤ ε * r / 4 := h0 _
    linarith [hG r, hG 0]
  obtain ⟨b,_,hb⟩ := exists_hasDerivAt_eq_slope D H hc.1
    (fun x _ => (hh x).continuousAt.continuousWithinAt) (fun x _ => hh x)
  have hdiff : |D 0 - D c| ≤ ε / 2 := by
    rw [sub_zero, eq_div_iff hc.1.ne'] at hb
    rw [abs_sub_comm, ← hb, abs_mul, abs_of_pos hc.1]
    exact (mul_le_mul (h2 _) hc.2.le hc.1.le hM).trans hm
  have hbound := abs_sub_le (D 0) (D c) 0
  rw [sub_zero, sub_zero] at hbound
  have : |D 0| ≤ ε := by linarith
  simpa [D] using this

variable {ι : Type} {L : Filter ι} {A C : ℝ} {f : ι → Scalar}

/-- Uniform convergence to zero for each fixed ordered derivative. -/
theorem pd_small (h : ∀ᶠ t in L, Control A C (f t))
    (hs : ∀ ε : ℝ, 0 < ε → ∀ᶠ t in L, ∀ p, |f t p| ≤ ε) (l : List Bool) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ t in L, ∀ p, |pd l (f t) p| ≤ ε := by
  induction l using List.reverseRecOn with
  | nil => exact hs
  | append_singleton l i ih =>
    intro ε hε
    -- The absolute value avoids any nontriviality assumption on the filter.
    let M := |C| * wt A (l.length + 2)
    have hM : 0 ≤ M := mul_nonneg (abs_nonneg C) (wt_pos A _).le
    let r := ε / (2 * (M + 1))
    have hr : 0 < r := by unfold r; positivity
    have hm : M * r ≤ ε / 2 := by
      unfold r
      rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by norm_num : (0:ℝ) < 2)]
      nlinarith
    filter_upwards [h, ih (ε * r / 4) (by positivity)] with t ht ht0
    have h2 (p) : |diff i (diff i (pd l (f t))) p| ≤ M := by
      have hb := ht.bound (l ++ [i,i]) p
      rw [pd_append, List.length_append] at hb
      exact hb.trans (mul_le_mul_of_nonneg_right (le_abs_self C) (wt_pos A _).le)
    intro p
    rw [pd_append]
    exact diff_small_at i (pd_smooth ht.smooth l) hM hr hm ht0 h2 p

/-- Increasing the scale uniformly absorbs the tail. This argument
also applies when the original exponent or the bound is zero. -/
private theorem wt_tail (A C : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → C * wt A n ≤ ε * wt (A+1) n := by
  obtain ⟨N,hN⟩ := exists_nat_gt (C / ε)
  refine ⟨N, fun n hn => ?_⟩
  have hc : C / ε ≤ Real.exp ((n:ℝ)^2) := by
    apply hN.le.trans
    apply (show (N : ℝ) ≤ n by exact_mod_cast hn).trans
    apply le_trans _ (Real.add_one_le_exp _)
    nlinarith [sq_nonneg ((n:ℝ) - 1)]
  have he : wt (A+1) n = Real.exp ((n:ℝ)^2) * wt A n := by
    unfold wt
    rw [← Real.exp_add]
    ring_nf
  rw [he, ← mul_assoc, mul_comm ε]
  exact mul_le_mul_of_nonneg_right ((div_le_iff₀ hε).mp hc) (wt_pos _ _).le

/-- A uniformly controlled family tending uniformly to zero becomes
arbitrarily small in the scale A + 1. -/
theorem control_small (h : ∀ᶠ t in L, Control A C (f t))
    (hs : ∀ ε : ℝ, 0 < ε → ∀ᶠ t in L, ∀ p, |f t p| ≤ ε) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ t in L, Control (A+1) ε (f t) := by
  intro ε hε
  obtain ⟨N,hN⟩ := wt_tail A C hε
  have hlo : ∀ᶠ t in L, ∀ l ∈ {l : List Bool | l.length ≤ N},
      ∀ p, |pd l (f t) p| ≤ ε * wt (A+1) l.length :=
    (eventually_all_finite (List.finite_length_le Bool N)).mpr fun l _ =>
      pd_small h hs l _ (mul_pos hε (wt_pos _ _))
  filter_upwards [h, hlo] with t ht hlow
  refine ⟨hε.le, ht.smooth, fun l p => ?_⟩
  rcases le_total l.length N with hl | hl
  · exact hlow l hl p
  · exact (ht.bound l p).trans (hN l.length hl)

end HyperbolicSpace.Annulus
