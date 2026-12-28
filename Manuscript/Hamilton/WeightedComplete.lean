import Manuscript.Hamilton.Bare

/-!
Completeness of Hamilton's sequence space. A Cauchy filter in all the
weights converges coordinatewise in the Banach space. Finite weighted
sums pass to that limit before invoking summability.
-/

noncomputable section
open Filter Topology
namespace Manuscript.Hamilton

universe u w
variable {B : Type w} [NormedAddCommGroup B]
  {X : Type u} {l : Filter X} [l.NeBot] {u : X → ℕ → B}

private theorem limit_sums {y : ℕ → B} (hu : ∀ a, fast (u a))
    (hy : ∀ j, Tendsto (fun a => u a j) l (𝓝 (y j)))
    (x : ℕ → B) (hx : fast x) {n : ℕ} {ε : ℝ}
    (h : ∀ᶠ a in l, weight n (x - u a) < ε) :
    Summable (fun j : ℕ => Real.exp ((n:ℝ)*j) * ‖(x-y) j‖) ∧ weight n (x-y) ≤ ε := by
  have hs (s : Finset ℕ) : ∑ j ∈ s, Real.exp ((n:ℝ)*j) * ‖(x-y) j‖ ≤ ε := by
    have ht : Tendsto (fun a => ∑ j ∈ s, Real.exp ((n:ℝ)*j) * ‖(x-u a) j‖)
        l (𝓝 (∑ j ∈ s, Real.exp ((n:ℝ)*j) * ‖(x-y) j‖)) :=
      tendsto_finset_sum s fun j _ => tendsto_const_nhds.mul
        (tendsto_const_nhds.sub (hy j)).norm
    apply le_of_tendsto ht
    filter_upwards [h] with a ha
    exact (((hx.sub (hu a)) n).sum_le_tsum s (fun _ _ => by positivity)).trans ha.le
  have hsum := summable_of_sum_le (fun _ => by positivity) hs
  exact ⟨hsum, hsum.tsum_le_of_sum_le hs⟩

theorem fast.limit [CompleteSpace B] (hu : ∀ a, fast (u a))
    (hc : ∀ n : ℕ, ∀ ε > (0:ℝ), ∀ᶠ t in l ×ˢ l, weight n (u t.1 - u t.2) < ε) :
    ∃ y : ℕ → B, fast y ∧ ∀ n : ℕ, ∀ ε > (0:ℝ), ∀ᶠ a in l, weight n (u a - y) < ε := by
  have hcoord (j : ℕ) : ∃ b, Tendsto (fun a => u a j) l (𝓝 b) := by
    rw [← cauchy_map_iff_exists_tendsto, IsUniformAddGroup.cauchy_map_iff_tendsto]
    refine ⟨inferInstance, Metric.tendsto_nhds.mpr fun ε hε => ?_⟩
    filter_upwards [hc 0 ε hε] with t ht
    rw [dist_zero_right]
    exact ((fast.coord_le_weight_zero ((hu t.1).sub (hu t.2)) j)).trans_lt ht
  choose y hy using hcoord
  have hb (n : ℕ) (ε : ℝ) (hε : 0 < ε) : ∀ᶠ a in l,
      Summable (fun j : ℕ => Real.exp ((n:ℝ)*j) * ‖(u a-y) j‖) ∧ weight n (u a-y) ≤ ε := by
    filter_upwards [(hc n ε hε).curry] with a ha
    exact limit_sums hu hy (u a) (hu a) ha
  refine ⟨y, fun n => ?_, fun n ε hε => ?_⟩
  · obtain ⟨a, has, _⟩ := (hb n 1 zero_lt_one).exists
    refine ((hu a n).add has).of_nonneg_of_le (fun _ => by positivity) ?_
    intro j
    simp only [Pi.sub_apply, ← mul_add]
    apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
    simpa using norm_sub_le (u a j) (u a j - y j)
  · filter_upwards [hb n _ (half_pos hε)] with a ha
    exact ha.2.trans_lt (half_lt_self hε)

end Manuscript.Hamilton
