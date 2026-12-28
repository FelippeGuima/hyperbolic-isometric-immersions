import Manuscript.Hamilton.TaylorScalar

/-!
Two real mean values give the quadratic error on a segment. To compare
two directions, bound the difference between their two short segments
and pass to the derivative. This avoids assuming additivity in a direction.
-/

noncomputable section
open Set Filter Topology
namespace Manuscript.Hamilton.Taylor

universe u
variable {E : Type u} [AddCommGroup E] [Module ℝ E]
  {U : Set E} {φ : E → ℝ} {D H : E → E → ℝ}
  {s : Seminorm ℝ E} {x p h : E} {δ A B : ℝ}

private theorem segment_mem (hx : s (x-p) ≤ δ) (hh : s (x+h-p) ≤ δ)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : s (x + t • h - p) ≤ δ := by
  have he : x + t • h = (1-t) • x + t • (x+h) := by
    rw [sub_smul, one_smul, smul_add]
    abel
  rw [he]
  exact (s.convex_closedBall p δ) (Seminorm.mem_closedBall _ |>.mpr hx)
    (Seminorm.mem_closedBall _ |>.mpr hh) (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)

/-- First mean value along the parameter interval [0,1]. -/
theorem LineData.mean (d : LineData U φ D H) (hU : ∀ y, s (y-p) ≤ δ → y ∈ U)
    (hx : s (x-p) ≤ δ) (hh : s (x+h-p) ≤ δ) :
    ∃ t ∈ Ioo (0:ℝ) 1, φ (x+h) - φ x = D (x + t • h) h := by
  have hd (t) (ht : t ∈ Icc (0:ℝ) 1) := d.first x h t (hU _ (segment_mem hx hh ht))
  obtain ⟨t, ht, he⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ => φ (x + t • h))
    (fun t : ℝ => D (x + t • h) h) zero_lt_one
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht => hd t (Ioo_subset_Icc_self ht))
  exact ⟨t, ht, by simpa using he.symm⟩

theorem LineData.lipschitz (d : LineData U φ D H) (hU : ∀ y, s (y-p) ≤ δ → y ∈ U)
    (hD : ∀ y, s (y-p) ≤ δ → ∀ u, |D y u| ≤ A * s u)
    {y : E} (hx : s (x-p) ≤ δ) (hy : s (y-p) ≤ δ) : |φ x - φ y| ≤ A * s (x-y) := by
  have hh : s (y + (x-y) - p) ≤ δ := by simpa using hx
  obtain ⟨t, ht, he⟩ := d.mean hU hy hh
  rw [add_sub_cancel] at he
  rw [he]
  exact hD _ (segment_mem hy hh (Ioo_subset_Icc_self ht)) _

theorem LineData.remainder (d : LineData U φ D H) (hU : ∀ y, s (y-p) ≤ δ → y ∈ U)
    (hH : ∀ y, s (y-p) ≤ δ → ∀ u, |H y u| ≤ B * (s u)^2)
    (hx : s (x-p) ≤ δ) (hh : s (x+h-p) ≤ δ) :
    |φ (x+h) - φ x - D x h| ≤ B * (s h)^2 := by
  obtain ⟨t, ht, he⟩ := d.mean hU hx hh
  have hd (a) (ha : a ∈ Icc (0:ℝ) t) :=
    d.second x h a (hU _ (segment_mem hx hh ⟨ha.1, ha.2.trans ht.2.le⟩))
  obtain ⟨a, ha, h'⟩ := exists_hasDerivAt_eq_slope (fun a : ℝ => D (x + a • h) h)
    (fun a : ℝ => H (x + a • h) h) ht.1
    (fun a ha => (hd a ha).continuousAt.continuousWithinAt)
    (fun a ha => hd a (Ioo_subset_Icc_self ha))
  simp only [sub_zero, zero_smul, add_zero] at h'
  rw [he, ← (eq_div_iff ht.1.ne').mp h', abs_mul, abs_of_pos ht.1]
  exact (mul_le_of_le_one_right (abs_nonneg _) ht.2.le).trans
    (hH _ (segment_mem hx hh ⟨ha.1.le, (ha.2.trans ht.2).le⟩) _)

/-- Compare a direction h to any other direction v with prescribed derivative z. -/
theorem LineData.compare (d : LineData U φ D H) (hU : ∀ y, s (y-p) ≤ δ → y ∈ U)
    (hD : ∀ y, s (y-p) ≤ δ → ∀ u, |D y u| ≤ A * s u)
    (hx : s (x-p) < δ) (h v : E) {z : ℝ}
    (hz : HasDerivAt (fun t : ℝ => φ (x + t • v)) z 0) :
    |D x h - z| ≤ A * s (h-v) := by
  have hev (u : E) : ∀ᶠ t : ℝ in 𝓝[≠] 0, s (x + t • u - p) ≤ δ := by
    have hc : Continuous (fun t : ℝ => s (x-p) + |t| * s u) := by fun_prop
    have h0 : s (x-p) + |(0:ℝ)| * s u < δ := by simpa using hx
    filter_upwards [(hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually
      (gt_mem_nhds h0)] with t ht
    rw [show x + t • u - p = (x-p) + t • u by abel]
    exact (map_add_le_add s _ _).trans (by rw [map_smul_eq_mul, Real.norm_eq_abs]; exact le_of_lt ht)
  have ht := ((d.first_zero (hU _ hx.le) h).sub hz).tendsto_slope_zero.abs
  simp only [Pi.sub_apply, zero_add, zero_smul, add_zero, sub_self, sub_zero, smul_eq_mul] at ht
  apply le_of_tendsto ht
  filter_upwards [hev h, hev v, self_mem_nhdsWithin] with t hh hv hn
  have hn' : t ≠ 0 := hn
  have he := d.lipschitz hU hD hh hv
  rw [add_sub_add_left_eq_sub, ← smul_sub, map_smul_eq_mul, Real.norm_eq_abs] at he
  rw [abs_mul, abs_inv]
  apply (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ |t|⁻¹)).trans
  rw [mul_left_comm, ← mul_assoc |t|⁻¹, inv_mul_cancel₀ (abs_ne_zero.mpr hn'), one_mul]

theorem LineData.estimate (d : LineData U φ D H) (hU : ∀ y, s (y-p) ≤ δ → y ∈ U)
    (hD : ∀ y, s (y-p) ≤ δ → ∀ u, |D y u| ≤ A * s u)
    (hH : ∀ y, s (y-p) ≤ δ → ∀ u, |H y u| ≤ B * (s u)^2)
    (hx : s (x-p) < δ) (hh : s (x+h-p) ≤ δ) (v : E) {z : ℝ}
    (hz : HasDerivAt (fun t : ℝ => φ (x + t • v)) z 0) :
    |φ (x+h) - φ x - z| ≤ max A B * ((s h)^2 + s (h-v)) := by
  apply (abs_sub_le _ (D x h) _).trans
  rw [mul_add]
  exact add_le_add
    ((d.remainder hU hH hx.le hh).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)))
    ((d.compare hU hD hx h v hz).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (apply_nonneg s _)))

end Manuscript.Hamilton.Taylor
