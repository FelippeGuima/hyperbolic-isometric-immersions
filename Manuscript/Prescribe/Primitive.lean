import Manuscript.Prescribe.JetOperations

/-! Smooth dependence of the integrated collar components, with fixed
initial value at the attachment circle and variable upper endpoint. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open Set Filter Topology
open scoped ContDiff Interval
namespace Manuscript.Prescribe

def primitive (a : ℝ) (f : ℝ → ℝ) (x : ℝ) := ∫ u in a..x, f u

theorem primitive_hasDeriv (a : ℝ) {f : ℝ → ℝ} (hf : Continuous f) (x : ℝ) :
    HasDerivAt (primitive a f) (f x) x :=
  intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable ..)
    (hf.stronglyMeasurableAtFilter _ _) hf.continuousAt

theorem primitive_deriv (a : ℝ) {f : ℝ → ℝ} (hf : Continuous f) :
    deriv (primitive a f) = f := funext fun x => (primitive_hasDeriv a hf x).deriv

theorem primitive_smooth (a : ℝ) {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (primitive a f) := by
  refine contDiff_infty_iff_deriv.mpr ⟨fun x => (primitive_hasDeriv a hf.continuous x).differentiableAt, ?_⟩
  rwa [primitive_deriv a hf.continuous]

variable {ι : Type} {L : Filter ι} {f : ι → ℝ → ℝ} {g : ℝ → ℝ}

theorem JetLimit.integrate (hf : JetLimit L f g) (a : ℝ) :
    JetLimit L (fun t => primitive a (f t)) (primitive a g) := by
  have hg := hf.limitSmooth.continuous
  apply JetLimit.of_derivative (hf.smooth.mono fun _ h => primitive_smooth a h)
    (primitive_smooth a hf.limitSmooth)
  · intro x
    let D : ι × ℝ → ℝ := fun q => primitive a (f q.1) q.2 - primitive a g q.2
    have hd : Tendsto D (L ×ˢ 𝓝 x) (𝓝 0) := by
      apply Metric.tendsto_nhds.mpr
      intro ε hε
      let C := ε / (|x-a|+2)
      have hc : 0 < C := by unfold C; positivity
      let K := Icc (min a x - 1) (max a x + 1)
      have hk : IsCompact K := isCompact_Icc
      have hu : ∀ᶠ t in L, ∀ u ∈ K, ‖f t u - g u‖ < C := by
        apply uniform_compact hk (fun q => ‖f q.1 q.2 - g q.2‖ < C)
        intro u _
        exact ((hf.value u).sub ((JetLimit.fixed L hf.limitSmooth).value u)).norm.eventually
          (gt_mem_nhds (by simpa using hc))
      filter_upwards [tendsto_fst.eventually hu, tendsto_fst.eventually hf.smooth,
        tendsto_snd.eventually (Metric.ball_mem_nhds x zero_lt_one)] with q hq hs hx
      have hx' : |q.2 - x| < 1 := by simpa [Metric.mem_ball, Real.dist_eq] using hx
      have hI : Ι a q.2 ⊆ K := by
        intro u hu
        obtain ⟨hu₁, hu₂⟩ := uIoc_subset_uIcc hu
        constructor
        · refine le_trans (le_min ?_ ?_) hu₁
          · linarith [min_le_left a x]
          · linarith [min_le_right a x,(abs_lt.mp hx').1]
        · refine le_trans hu₂ (max_le ?_ ?_)
          · linarith [le_max_left a x]
          · linarith [le_max_right a x,(abs_lt.mp hx').2]
      rw [dist_zero_right]
      unfold D primitive
      rw [← intervalIntegral.integral_sub (hs.continuous.intervalIntegrable ..)
        (hg.intervalIntegrable ..)]
      apply lt_of_le_of_lt (intervalIntegral.norm_integral_le_of_norm_le_const
        (C := C) fun u h => (hq u (hI h)).le)
      calc
        C * |q.2-a| < C * (|x-a| + 2) := by
          apply mul_lt_mul_of_pos_left _ hc
          linarith [abs_sub_le q.2 x a]
        _ = ε := div_mul_cancel₀ _ (by positivity)
    have hv := ((primitive_smooth a hf.limitSmooth).continuous.continuousAt
      (x := x)).tendsto.comp (tendsto_snd (f := L))
    simpa [D,Function.comp_def] using hd.add hv
  · apply hf.congr
    · filter_upwards [hf.smooth] with t ht using (primitive_deriv a ht.continuous).symm
    · exact (primitive_deriv a hg).symm

end Manuscript.Prescribe
