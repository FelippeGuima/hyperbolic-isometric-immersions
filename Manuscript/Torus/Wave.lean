import Manuscript.Torus.Data

/-! # Derivative bounds for the Fourier modes -/

noncomputable section
open Real
namespace Manuscript.Torus

private def phase (L : ℝ) (j : ℤ × ℤ) : (ℝ × ℝ) →L[ℝ] ℂ where
  toFun p := (((2*π*(j.1:ℝ)*p.1/L + (j.2:ℝ)*p.2 : ℝ) : ℂ) * Complex.I)
  map_add' x y := by
    simp only [Prod.fst_add,Prod.snd_add]
    push_cast
    ring
  map_smul' c x := by
    simp only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul,RingHom.id_apply,Complex.real_smul]
    push_cast
    ring
  cont := by fun_prop

private theorem phase_bound {L : ℝ} (hL : 0 < L) (j : ℤ × ℤ) :
    ‖phase L j‖ ≤ (2*π/L + 1) * size j := by
  have hs := size_pos j
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro p
  have h₁ : |(j.1:ℝ)| ≤ size j := (le_max_left ..).trans (le_add_of_nonneg_left zero_le_one)
  have h₂ : |(j.2:ℝ)| ≤ size j := (le_max_right ..).trans (le_add_of_nonneg_left zero_le_one)
  have hp₁ : |p.1| ≤ ‖p‖ := by rw [Prod.norm_def, ← Real.norm_eq_abs]; exact le_max_left ..
  have hp₂ : |p.2| ≤ ‖p‖ := by rw [Prod.norm_def, ← Real.norm_eq_abs]; exact le_max_right ..
  change ‖(((2*π*(j.1:ℝ)*p.1/L + (j.2:ℝ)*p.2 : ℝ) : ℂ) * Complex.I)‖ ≤ _
  rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  refine (abs_add_le _ _).trans ?_
  rw [abs_div, abs_mul, abs_mul, abs_mul _ p.2, abs_of_pos hL,
    abs_of_pos (by positivity : 0 < 2*π)]
  calc
    _ ≤ 2*π*size j*‖p‖/L + size j*‖p‖ := by gcongr
    _ = _ := by ring

private theorem norm_exp_derivative (k : ℕ) (z : ℂ) :
    ‖iteratedFDeriv ℝ k Complex.exp z‖ = ‖Complex.exp z‖ := by
  have h : ContDiffAt ℂ k Complex.exp z := Complex.contDiff_exp.contDiffAt
  rw [← h.restrictScalars_iteratedFDeriv (𝕜 := ℝ), Function.comp_apply,
    ContinuousMultilinearMap.norm_restrictScalars, norm_iteratedFDeriv_eq_norm_iteratedDeriv,
    iteratedDeriv_eq_iterate, Complex.iter_deriv_exp]

theorem wave_bound {L : ℝ} (hL : 0 < L) (k : ℕ) :
    ∃ C > (0:ℝ), ∀ j p, ‖iteratedFDeriv ℝ k (wave L j) p‖ ≤ C * (size j)^k := by
  refine ⟨(2*π/L + 1)^k,by positivity,?_⟩
  intro j p
  change ‖iteratedFDeriv ℝ k (Complex.exp ∘ phase L j) p‖ ≤ _
  rw [(phase L j).iteratedFDeriv_comp_right (n := k) Complex.contDiff_exp p le_rfl]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [norm_exp_derivative, show ‖Complex.exp (phase L j p)‖ = 1 from wave_norm L j p,
    one_mul, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (phase_bound hL j) k

end Manuscript.Torus
