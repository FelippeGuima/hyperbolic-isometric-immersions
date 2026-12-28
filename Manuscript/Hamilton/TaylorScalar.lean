import Manuscript.Hamilton.Data

/-! Scalar tests of directional derivatives and estimates along real lines. -/

noncomputable section
open Set Filter Topology
namespace Manuscript.Hamilton

universe u v
variable {E : Type u} [AddCommGroup E] [Module ℝ E]
  {F : Type v} [AddCommGroup F] [Module ℝ F]

namespace Taylor

/-- A continuous scalar functional realizes a given seminorm at one vector.
This argument allows nontrivial kernels of the individual seminorms. -/
theorem support [TopologicalSpace F] [IsTopologicalAddGroup F]
    (s : Seminorm ℝ F) (hs : Continuous s) (x : F) :
    ∃ L : F →L[ℝ] ℝ, L x = s x ∧ ∀ y, |L y| ≤ s y := by
  by_cases hx : x = 0
  · exact ⟨0, by simp [hx], fun y => by simp⟩
  let l : F →ₗ.[ℝ] ℝ := LinearPMap.mkSpanSingleton x (s x) hx
  have hp : ∀ y : l.domain, l y ≤ s y := by
    rintro ⟨y, hy⟩
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hy
    rw [LinearPMap.mkSpanSingleton'_apply, smul_eq_mul, map_smul_eq_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (le_abs_self c) (apply_nonneg s x)
  obtain ⟨g, hg, hb⟩ := exists_extension_of_le_sublinear l s
    (fun c hc y => by rw [map_smul_eq_mul, Real.norm_eq_abs, abs_of_pos hc])
    (map_add_le_add s) hp
  have he : g x = s x := by
    rw [← l.domain.coe_mk x (Submodule.mem_span_singleton_self _), hg,
      LinearPMap.mkSpanSingleton'_apply_self]
  have ha (y : F) : |g y| ≤ s y := by
    refine abs_le.mpr ⟨?_, hb y⟩
    have h := hb (-y)
    rw [map_neg, map_neg_eq_map] at h
    exact neg_le.mp h
  have hc : Continuous g := by
    apply continuous_of_continuousAt_zero g
    change Tendsto g (𝓝 0) (𝓝 (g 0))
    rw [map_zero]
    exact squeeze_zero_norm (a := s) (fun y => by rw [Real.norm_eq_abs]; exact ha y)
      (by simpa using hs.tendsto (0 : F))
  exact ⟨⟨g, hc⟩, he, ha⟩

theorem line_derivative [TopologicalSpace F] {Φ : E → F} {x h : E} {w : F}
    (L : F →L[ℝ] ℝ) (t : ℝ) (hd : hasVariation Φ (x + t • h) h w) :
    HasDerivAt (fun u : ℝ => L (Φ (x + u • h))) (L w) t := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have he := (L.continuous.tendsto w).comp hd
  simpa only [Function.comp_def, map_smul, map_sub, add_smul, add_assoc] using he

theorem line_zero [TopologicalSpace F] {Φ : E → F} {x h : E} {w : F}
    (L : F →L[ℝ] ℝ) (hd : hasVariation Φ x h w) :
    HasDerivAt (fun u : ℝ => L (Φ (x + u • h))) (L w) 0 :=
  line_derivative L 0 (by simpa using hd)

variable
  {U : Set E} {φ : E → ℝ} {D H : E → E → ℝ}

/-- D and H give first and second derivatives along each line. -/
structure LineData (U : Set E) (φ : E → ℝ) (D H : E → E → ℝ) : Prop where
  first : ∀ x h (t : ℝ), x + t • h ∈ U →
    HasDerivAt (fun u : ℝ => φ (x + u • h)) (D (x + t • h) h) t
  second : ∀ x h (t : ℝ), x + t • h ∈ U →
    HasDerivAt (fun u : ℝ => D (x + u • h) h) (H (x + t • h) h) t

theorem LineData.first_zero (d : LineData U φ D H) {x : E} (hx : x ∈ U) (h : E) :
    HasDerivAt (fun u : ℝ => φ (x + u • h)) (D x h) 0 := by
  simpa using d.first x h 0 (by simpa using hx)

theorem LineData.second_zero (d : LineData U φ D H) {x : E} (hx : x ∈ U) (h : E) :
    HasDerivAt (fun u : ℝ => D (x + u • h) h) (H x h) 0 := by
  simpa using d.second x h 0 (by simpa using hx)

theorem LineData.first_smul (d : LineData U φ D H) {x : E} (hx : x ∈ U) (h : E) (a : ℝ) :
    D x (a • h) = a * D x h := by
  have h₁ : HasDerivAt (fun t : ℝ => φ (x + t • h)) (D x h) (0 * a) := by
    simpa using d.first_zero hx h
  have h₂ := h₁.comp 0 ((hasDerivAt_id' (0:ℝ)).mul_const a)
  apply (d.first_zero hx (a • h)).unique
  simpa only [Function.comp_def, mul_smul, one_mul, mul_comm (D x h)] using h₂

theorem LineData.second_smul [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    (d : LineData U φ D H) (ho : IsOpen U)
    {x : E} (hx : x ∈ U) (h : E) (a : ℝ) : H x (a • h) = a^2 * H x h := by
  have h₁ : HasDerivAt (fun t : ℝ => D (x + t • h) h) (H x h) (0 * a) := by
    simpa using d.second_zero hx h
  have h₂ := (h₁.comp 0 ((hasDerivAt_id' (0:ℝ)).mul_const a)).const_mul a
  rw [show a^2 * H x h = a * (H x h * (1 * a)) by ring]
  apply (d.second_zero hx (a • h)).unique
  apply h₂.congr_of_eventuallyEq
  have he : ∀ᶠ t : ℝ in 𝓝 0, x + t • (a • h) ∈ U :=
    (show Continuous (fun t : ℝ => x + t • (a • h)) by fun_prop).continuousAt.eventually
      (ho.mem_nhds (by simpa using hx))
  filter_upwards [he] with t ht
  simpa only [Function.comp_def, mul_smul] using d.first_smul ht h a

/-- Scaling by positive numbers alone suffices, including directions
whose controlling seminorm is zero. -/
theorem bound_homogeneous (s : Seminorm ℝ E) (d : ℕ) (g : E → ℝ) {δ K : ℝ}
    (hδ : 0 < δ) (hh : ∀ h (a : ℝ), g (a • h) = a^d * g h)
    (hb : ∀ h, s h ≤ δ → |g h| ≤ K) (h : E) :
    |g h| ≤ (K / δ^d) * (s h)^d := by
  have hc : Continuous (fun b : ℝ => K / δ^d * b^d) := by fun_prop
  apply ge_of_tendsto (hc.continuousWithinAt (x := s h) (s := Ioi (s h))).tendsto
  filter_upwards [self_mem_nhdsWithin] with b hb'
  have hsb : s h < b := hb'
  have hbp := (apply_nonneg s h).trans_lt hsb
  have hle : s ((δ / b) • h) ≤ δ := by
    rw [map_smul_eq_mul, Real.norm_eq_abs, abs_of_pos (div_pos hδ hbp)]
    exact (mul_le_mul_of_nonneg_left hsb.le (div_pos hδ hbp).le).trans_eq
      (div_mul_cancel₀ _ hbp.ne')
  have h0 := hb _ hle
  rw [hh, abs_mul, abs_of_pos (pow_pos (div_pos hδ hbp) _), div_pow] at h0
  exact (le_div_iff₀' (div_pos (pow_pos hδ d) (pow_pos hbp d))).mpr h0 |>.trans_eq
    (by field_simp)

end Taylor
end Manuscript.Hamilton
