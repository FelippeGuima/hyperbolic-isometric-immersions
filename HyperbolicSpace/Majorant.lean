import Mathlib

/-! A scalar schedule for the quadratic iteration with exponential cost
in the reciprocal of each increase of scale. -/

noncomputable section

namespace HyperbolicSpace.Annulus

/-- Error and correction budgets for a Newton iteration using at most
one unit of scale. -/
structure Schedule (A K δ : ℝ) where
  scale : ℕ → ℝ
  error : ℕ → ℝ
  size : ℕ → ℝ
  start : scale 0 = A
  lower : ∀ j, A ≤ scale j
  upper : ∀ j, scale j ≤ A + 1
  step : ∀ j, scale j < scale (j + 1)
  pos : ∀ j, 0 < error j
  nonneg : ∀ j, 0 ≤ size j
  cost : ∀ j, Real.exp (K / (scale (j + 1) - scale j)) * error j ≤ size j
  quadratic : ∀ j, 36 * size j ^ 2 ≤ error (j + 1)
  summable : Summable size
  small : ∑' j, size j ≤ δ

/-- Bernoulli's inequality gives a geometric majorant independent of the
scale parameter. -/
private theorem correction_bound {D δ : ℝ} (hd : 0 < δ) (hD : 3 ≤ D) (hm : 2 / δ ≤ D)
    (j : ℕ) : Real.exp (-D * (4/3)^j) ≤ δ / 2 * (1/2)^j := by
  have hb : 1 + (j : ℝ) * (1/3) ≤ (4/3 : ℝ)^j := by
    convert one_add_mul_le_pow (show (-2 : ℝ) ≤ 1/3 by norm_num) j using 2
    norm_num
  have h₁ : Real.exp (-D) ≤ δ / 2 := by
    rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
    have he : 2 / δ ≤ Real.exp D := hm.trans (by linarith [Real.add_one_le_exp D])
    linarith [(div_le_iff₀ hd).mp he]
  have h₂ : Real.exp (-1) ≤ (1/2 : ℝ) := by
    rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
    linarith [Real.add_one_le_exp 1]
  calc
    _ ≤ Real.exp (-D + j * (-1)) := by
      apply Real.exp_monotone
      nlinarith [mul_le_mul_of_nonneg_left hb (show 0 ≤ D by linarith),
        mul_le_mul_of_nonneg_right hD (Nat.cast_nonneg (α := ℝ) j)]
    _ = Real.exp (-D) * Real.exp (-1)^j := by rw [Real.exp_add, Real.exp_nat_mul]
    _ ≤ _ := mul_le_mul h₁ (pow_le_pow_left₀ (Real.exp_pos _).le h₂ j)
      (by positivity) (by positivity)

/-- The scale gaps are (3/4)^j / 4. The exponent D controls the size of
the corrections, and the extra 4K in the error exponent pays for each gap. -/
theorem schedule_exists (A K δ : ℝ) (hK : 0 ≤ K) (hd : 0 < δ) :
    Nonempty (Schedule A K δ) := by
  let D : ℝ := 54 + 8*K + 2/δ
  let scale (j : ℕ) := A + 1 - (3/4 : ℝ)^j
  let error (j : ℕ) := Real.exp (-(D + 4*K) * (4/3)^j)
  let size (j : ℕ) := Real.exp (-D * (4/3)^j)
  have hd' : 0 < 2/δ := by positivity
  have hD : 54 + 8*K ≤ D := le_add_of_nonneg_right hd'.le
  have hgap (j : ℕ) : scale (j + 1) - scale j = (1/4 : ℝ) * (3/4)^j := by
    unfold scale
    rw [pow_succ]
    ring
  have hs (j : ℕ) : 0 ≤ size j := (Real.exp_pos _).le
  have hgeom : Summable (fun j : ℕ => δ / 2 * (1 / 2 : ℝ)^j) :=
    (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num)).mul_left _
  have hb (j : ℕ) : size j ≤ δ / 2 * (1/2)^j :=
    correction_bound hd (by linarith) (by unfold D; linarith) j
  have hsum := Summable.of_nonneg_of_le hs hb hgeom
  refine ⟨⟨scale, error, size, ?_, ?_, ?_, ?_, fun _ => Real.exp_pos _, hs, ?_, ?_,
    hsum, ?_⟩⟩
  · simp [scale]
  · intro j
    unfold scale
    linarith [pow_le_one₀ (n := j) (by norm_num : (0 : ℝ) ≤ 3/4) (by norm_num)]
  · intro j
    exact sub_le_self _ (by positivity : 0 ≤ (3/4 : ℝ)^j)
  · intro j
    rw [← sub_pos, hgap]
    positivity
  · intro j
    unfold error size
    rw [← Real.exp_add, Real.exp_le_exp, hgap, div_eq_mul_inv, mul_inv_rev, ← inv_pow]
    norm_num
    linarith
  · intro j
    have hp : 1 ≤ (4/3 : ℝ)^j := one_le_pow₀ (by norm_num)
    have h₁ : 36 ≤ Real.exp 36 := by linarith [Real.add_one_le_exp 36]
    unfold size error
    refine (mul_le_mul_of_nonneg_right h₁ (sq_nonneg _)).trans ?_
    rw [sq, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp, pow_succ]
    linarith [mul_le_mul_of_nonneg_right hD (by positivity : 0 ≤ (4/3 : ℝ)^j)]
  · refine (hsum.tsum_le_tsum hb hgeom).trans ?_
    rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    norm_num

end HyperbolicSpace.Annulus
