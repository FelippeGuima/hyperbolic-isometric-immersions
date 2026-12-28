import Manuscript.Hamilton.Data

/-! # The two exponential estimates on Hamilton's sequence space

Cutting at a real parameter t keeps precisely the coordinates i ≤ t.
The complementary projection gains derivatives without a rounding loss. -/

noncomputable section
namespace Manuscript.Hamilton

universe w
variable {B : Type w} [NormedAddCommGroup B] [NormedSpace ℝ B]

def cut (t : ℝ) : (ℕ → B) →ₗ[ℝ] (ℕ → B) where
  toFun x i := if (i : ℝ) ≤ t then x i else 0
  map_add' x y := by ext i; by_cases h : (i : ℝ) ≤ t <;> simp [h]
  map_smul' c x := by ext i; by_cases h : (i : ℝ) ≤ t <;> simp [h]

theorem cut_apply (t : ℝ) (x : ℕ → B) (i : ℕ) :
    cut t x i = if (i : ℝ) ≤ t then x i else 0 := rfl

theorem fast.cut_fast {x : ℕ → B} (hx : fast x) (t : ℝ) : fast (cut t x) := by
  intro n
  refine Summable.of_nonneg_of_le (fun _ => by positivity) ?_ (hx n)
  intro i
  rw [cut_apply]
  split <;> simp
  positivity

theorem fast.sub_cut {x : ℕ → B} (hx : fast x) (t : ℝ) : fast (x - cut t x) := by
  intro n
  refine Summable.of_nonneg_of_le (fun _ => by positivity) ?_ (hx n)
  intro i
  rw [Pi.sub_apply, cut_apply]
  split <;> simp
  positivity

theorem fast.weight_cut {x : ℕ → B} (hx : fast x) (n m : ℕ) (t : ℝ) :
    weight n (cut t x) ≤ Real.exp (max ((n:ℝ)-m) 0 * t) * weight m x := by
  unfold weight
  rw [← tsum_mul_left]
  refine (hx.cut_fast t n).tsum_le_tsum ?_ ((hx m).mul_left _)
  intro i
  rw [cut_apply]
  split_ifs with hi
  · rw [← mul_assoc, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (norm_nonneg _)
    have h := mul_le_mul_of_nonneg_right (le_max_left ((n:ℝ)-m) 0) (Nat.cast_nonneg (α := ℝ) i)
    linarith only [h,mul_le_mul_of_nonneg_left hi (le_max_right ((n:ℝ)-m) 0)]
  · rw [norm_zero, mul_zero]
    positivity

theorem fast.weight_sub_cut {x : ℕ → B} (hx : fast x) {n m : ℕ} (hnm : n ≤ m) (t : ℝ) :
    weight n (x - cut t x) ≤ Real.exp (((n:ℝ)-m) * t) * weight m x := by
  unfold weight
  rw [← tsum_mul_left]
  refine (hx.sub_cut t n).tsum_le_tsum ?_ ((hx m).mul_left _)
  intro i
  rw [Pi.sub_apply, cut_apply]
  split_ifs with hi
  · rw [sub_self, norm_zero, mul_zero]
    positivity
  · rw [sub_zero, ← mul_assoc, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (norm_nonneg _)
    have h : (n:ℝ) ≤ m := by exact_mod_cast hnm
    linarith only [mul_le_mul_of_nonpos_left (le_of_not_ge hi) (sub_nonpos.mpr h)]

end Manuscript.Hamilton
