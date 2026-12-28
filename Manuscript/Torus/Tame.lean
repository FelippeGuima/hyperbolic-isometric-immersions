import Manuscript.Torus.Series
import Manuscript.Torus.Analysis

/-! The tame retraction of smooth scalar functions on a rectangular torus.
The two shifts are independent of the order and the angular frequency. -/
noncomputable section
open Real
namespace Manuscript.Torus
open Hamilton

variable {L : ℝ} (hL : 0 < L)

def synthesis (x : ℕ → Block) : space L := by
  classical
  exact if hx : fast x then ⟨synth L x,synth_smooth hL hx⟩ else 0

theorem synthesis_apply {x : ℕ → Block} (hx : fast x) (p : ℝ × ℝ) :
    (synthesis hL x).val p = synth L x p := by
  simp only [synthesis,dif_pos hx]

theorem synthesis_analysis : Function.LeftInverse (synthesis hL) (analysis hL) := by
  intro f
  apply Subtype.ext
  funext p
  rw [synthesis_apply hL (analysis_fast hL f)]
  have hs := reconstruction hL f.property p
  unfold synth
  have he : (fun j => mode L (analysis hL f) j p) = (fun j => (coeff L f j * wave L j p).re) := by
    funext j
    rw [mode_apply,analysis_bin]
  rw [he,← Complex.re_tsum hs.summable,hs.tsum_eq]
  rfl

theorem fast_linear {x y : ℕ → Block} (hx : fast x) (hy : fast y) (t : ℝ) :
    fast (t • x + y) := by
  intro n
  refine (((hx n).mul_left ‖t‖).add (hy n)).of_nonneg_of_le (fun _ => by positivity) ?_
  intro i
  simp only [Pi.add_apply,Pi.smul_apply]
  rw [mul_left_comm,← mul_add]
  exact mul_le_mul_of_nonneg_left (by rw [← norm_smul]; exact norm_add_le _ _) (exp_pos _).le

theorem synthesis_linear {x y : ℕ → Block} (hx : fast x) (hy : fast y) (t : ℝ) :
    synthesis hL (t • x + y) = t • synthesis hL x + synthesis hL y := by
  apply Subtype.ext
  funext p
  change (synthesis hL _).val p = t * (synthesis hL x).val p + (synthesis hL y).val p
  rw [synthesis_apply _ (fast_linear hx hy t),synthesis_apply _ hx,synthesis_apply _ hy]
  unfold synth
  rw [← tsum_mul_left,← Summable.tsum_add ((mode_summable hL hx p).mul_left t)
    (mode_summable hL hy p)]
  apply tsum_congr
  intro j
  simp only [mode_apply,Pi.add_apply,Pi.smul_apply,BoundedContinuousFunction.add_apply,
    BoundedContinuousFunction.smul_apply,add_mul,Complex.add_re,smul_mul_assoc,Complex.smul_re,smul_eq_mul]

theorem synthesis_bound (n : ℕ) : ∃ C > (0:ℝ), ∀ x, fast x →
    (grading hL).norm n (synthesis hL x) ≤ C * weight (n+4) x := by
  choose B hb h using synth_estimate hL
  let A := ∑ i ∈ Finset.range (n+1), B i
  have ha : 0 ≤ A := Finset.sum_nonneg (fun i _ => hb i)
  refine ⟨A+1,by positivity,fun x hx => ?_⟩
  have hw := weight_nonneg (n+4) x
  apply Grading.upper.le
  refine ⟨by positivity,fun i hi p _ => ?_⟩
  have he : (synthesis hL x).val = synth L x := funext fun p => synthesis_apply hL hx p
  rw [iteratedFDerivWithin_univ,he]
  have hs : B i ≤ A := Finset.single_le_sum (f := B) (fun j _ => hb j)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))
  exact (h i x hx p).trans (mul_le_mul (by linarith) (hx.weight_mono (Nat.add_le_add_right hi 4))
    (weight_nonneg _ _) (by positivity))

/-- The smooth functions on the double form a tame direct summand of Σ(Block). -/
theorem bare : BareTame.{0,0} (grading hL).norm :=
  ⟨(grading hL).mono,Block,inferInstance,inferInstance,inferInstance,analysis hL,synthesis hL,
    analysis_fast hL,synthesis_analysis hL,fun _ _ hx hy t => synthesis_linear hL hx hy t,
    ⟨1,0,fun n _ => analysis_bound hL n⟩,⟨4,0,fun n _ => synthesis_bound hL n⟩⟩

end Manuscript.Torus
