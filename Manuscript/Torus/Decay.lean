import Manuscript.Torus.Slice

/-! # Uniform rapid decay on the two-dimensional lattice

Interchange the two integrations when the angular frequency dominates.
Each slice then uses only derivatives along a single coordinate direction. -/

noncomputable section
open Real MeasureTheory Set
open scoped ContDiff

namespace Manuscript.Torus

private theorem swap_rect {L T : ℝ} (hL : 0 < L) (hT : 0 < T)
    {g : ℝ → ℝ → ℂ} (hg : Continuous (Function.uncurry g)) :
    (∫ θ in (0:ℝ)..T, ∫ x in (0:ℝ)..L, g x θ) =
      ∫ x in (0:ℝ)..L, ∫ θ in (0:ℝ)..T, g x θ := by
  simp_rw [intervalIntegral.integral_of_le hT.le, intervalIntegral.integral_of_le hL.le]
  symm
  apply integral_integral_swap
  rw [Measure.prod_restrict]
  change IntegrableOn _ _ _
  exact (ContinuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
    hg.continuousOn).mono_set (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)

theorem coeff_swap {L : ℝ} (hL : 0 < L) {f : ℝ × ℝ → ℝ} (hf : Continuous f)
    (j : ℤ × ℤ) : coeff L f j =
      single L (fun x => single (2*π) (fun θ => (f (x,θ) : ℂ)) j.2) j.1 := by
  let g := fun x θ : ℝ => fourier (-j.2) (θ : AddCircle (2*π)) *
    (fourier (-j.1) (x : AddCircle L) * (f (x,θ) : ℂ))
  have hg : Continuous (Function.uncurry g) :=
    ((continuous_wavelet (2*π) (-j.2)).comp continuous_snd).mul
      (((continuous_wavelet L (-j.1)).comp continuous_fst).mul (Complex.continuous_ofReal.comp hf))
  unfold coeff single
  simp_rw [mul_smul_comm, ← intervalIntegral.integral_const_mul, intervalIntegral.integral_smul]
  rw [smul_comm, swap_rect hL (by positivity : 0 < 2*π) hg]
  simp only [g, mul_left_comm (fourier (-j.2) _)]

variable {L : ℝ} {f : ℝ × ℝ → ℝ}

private theorem line_bound (hf : ContDiff ℝ ∞ f) {i : ℕ} {M : ℝ}
    (hm : ∀ p, ‖iteratedFDeriv ℝ i f p‖ ≤ M)
    (g : ℝ →L[ℝ] ℝ × ℝ) (hg : ‖g 1‖ = 1) (q : ℝ × ℝ) (t : ℝ) :
    ‖iteratedDeriv i (fun t => f (g t + q)) t‖ ≤ M := by
  let F := fun p => f (p+q)
  have hF : ContDiff ℝ ∞ F := hf.comp (contDiff_id.add contDiff_const)
  change ‖iteratedDeriv i (F ∘ g) t‖ ≤ M
  rw [iteratedDeriv_eq_iteratedFDeriv, g.iteratedFDeriv_comp_right hF t
    (WithTop.coe_le_coe.mpr le_top), ContinuousMultilinearMap.compContinuousLinearMap_apply]
  refine (ContinuousMultilinearMap.le_opNorm _ _).trans ?_
  unfold F
  rw [iteratedFDeriv_comp_add_right]
  simpa [hg] using hm (g t + q)

/-- Each order k has a constant independent of the function and the frequency. -/
theorem coeff_decay (hL : 0 < L) (k : ℕ) :
    ∃ C > (0:ℝ), ∀ {f : ℝ × ℝ → ℝ}, Smooth L f → ∀ {M : ℝ}, 0 ≤ M →
      (∀ i ≤ k, ∀ p, ‖iteratedFDeriv ℝ i f p‖ ≤ M) →
      ∀ j, ‖coeff L f j‖ ≤ C * M / (size j)^k := by
  have hT : 0 < 2*π := by positivity
  let A := (max 1 (L/π))^k
  let B := (max 1 ((2*π)/π))^k
  refine ⟨max A B,lt_of_lt_of_le (by unfold A; positivity) (le_max_left ..),?_⟩
  intro f hf M hM hm j
  rcases le_total |(j.2:ℝ)| |(j.1:ℝ)| with h | h
  · unfold coeff size
    rw [max_eq_left h]
    apply single_bound hT
    intro θ
    have hg : ContDiff ℝ ∞ (fun x : ℝ => f (x,θ)) :=
      hf.1.comp (contDiff_id.prodMk contDiff_const)
    have hp : Function.Periodic (fun x : ℝ => f (x,θ)) L := fun x => hf.2.1 (x,θ)
    refine (single_decay hL hg hp k hM ?_ j.1).trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left ..) hM) (by positivity))
    intro i hi t
    simpa only [ContinuousLinearMap.inl_apply,Prod.mk_add_mk,add_zero,zero_add] using
      line_bound hf.1 (hm i hi) (ContinuousLinearMap.inl ℝ ℝ ℝ)
        (by simp [Prod.norm_def]) (0,θ) t
  · rw [coeff_swap hL hf.1.continuous, size, max_eq_right h]
    apply single_bound hL
    intro x
    have hg : ContDiff ℝ ∞ (fun θ : ℝ => f (x,θ)) :=
      hf.1.comp (contDiff_const.prodMk contDiff_id)
    have hp : Function.Periodic (fun θ : ℝ => f (x,θ)) (2*π) := fun θ => hf.2.2 (x,θ)
    refine (single_decay hT hg hp k hM ?_ j.2).trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right ..) hM) (by positivity))
    intro i hi t
    simpa only [ContinuousLinearMap.inr_apply,Prod.mk_add_mk,add_zero,zero_add] using
      line_bound hf.1 (hm i hi) (ContinuousLinearMap.inr ℝ ℝ ℝ)
        (by simp [Prod.norm_def]) (x,0) t

end Manuscript.Torus
