import Manuscript.SeriesInput
import HyperbolicPlane.Cells

/-! Uniform bounds on the two-sided strips of §3. At a shared endpoint even one
of the closed strips suffices to determine the derivative of a smooth map. -/
noncomputable section
open Set HyperbolicPlane.Profiles

namespace IndependentApproximation

theorem strip_frequency {b : Strip} {t : ℝ} (ht : onStrip b t) : a t ^ 8 ≤ 4 * d b := by
  cases b with
  | none =>
    simpa [a, d, multiplier] using (cell_frequency_bounds .center t ht).1
  | some n =>
    have hc : belongs (.positive n) |t| := ht
    simpa [a, d, multiplier] using (cell_frequency_bounds (.positive n) |t| hc).1

private theorem diff_on_substrip {b : Strip} {p : Plane} {lo hi : ℝ} (h : lo < hi)
    (hp : p.1 ∈ Icc lo hi) (hs : ∀ t ∈ Icc lo hi, onStrip b t) :
    UniqueDiffWithinAt ℝ {u : Plane | onStrip b u.1} p :=
  (((uniqueDiffOn_Icc h).prod (uniqueDiffOn_univ (𝕜 := ℝ) (E := ℝ))) p
    ⟨hp, mem_univ _⟩).mono (fun q hq => hs q.1 hq.1)

theorem strip_uniqueDiff (p : Plane) :
    ∃ b : Strip, onStrip b p.1 ∧ UniqueDiffWithinAt ℝ {u : Plane | onStrip b u.1} p := by
  have h := cellAt_spec p.1
  generalize cellAt p.1 = cell at h
  have hw : 0 < h₀ := width_pos
  cases cell with
  | center =>
    have hp : |p.1| ≤ h₀ := h
    exact ⟨none, hp, diff_on_substrip (neg_lt_self hw) (abs_le.mp hp)
      (fun _ ht => abs_le.mpr ht)⟩
  | positive n =>
    let lo := ((n:ℝ)+1)*h₀
    let hi := ((n:ℝ)+2)*h₀
    have hp : p.1 ∈ Icc lo hi := h
    have hs (t : ℝ) (ht : t ∈ Icc lo hi) : onStrip (some n) t := by
      have ht0 : 0 ≤ t := (show 0 ≤ lo from by unfold lo; positivity).trans ht.1
      simpa only [onStrip, abs_of_nonneg ht0] using
        (show ((n:ℝ)+1)*h₀ ≤ t ∧ t ≤ ((n:ℝ)+2)*h₀ from ht)
    exact ⟨some n, hs _ hp, diff_on_substrip (by unfold lo hi; nlinarith) hp hs⟩
  | negative n =>
    let lo := ((n:ℝ)+1)*h₀
    let hi := ((n:ℝ)+2)*h₀
    have hp : -p.1 ∈ Icc lo hi := h
    have hp' : p.1 ∈ Icc (-hi) (-lo) := ⟨neg_le.mp hp.2, le_neg.mp hp.1⟩
    have hs (t : ℝ) (ht : t ∈ Icc (-hi) (-lo)) : onStrip (some n) t := by
      have ht0 : t ≤ 0 := ht.2.trans (neg_nonpos.mpr (by unfold lo; positivity))
      rw [onStrip, abs_of_nonpos ht0]
      exact ⟨le_neg.mpr ht.2, neg_le.mpr ht.1⟩
    exact ⟨some n, hs _ hp', diff_on_substrip (by unfold lo hi; nlinarith) hp' hs⟩

end IndependentApproximation
